import Paper.ActiveSecurity

/-!
# Sequential zero knowledge with an explicit polynomial circuit bound

The fixed instance, witness, and auxiliary string may vary arbitrarily
with the parameter. Real and simulated views include all the state of
the learning verifier. The simulator itself evaluates the public-input
function below, irrespective of the word used in the real interaction.
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit
open Rates Binding Codec Protocol Game Stretch
open scoped Classical

variable {p : ℕ → Params} {s : ℕ → ℕ} {G : ∀ n, Generator (p n)}
variable {A B X : ℕ → Type} {S : Ports X}
variable {Q : Ports A} {R : Ports B}

def simulator {p : Params} {A R : Type} (V : Plan p A) (P : Public p)
    (G : Generator p) (s : ℕ) (init : R → A) (t : R × TrainingTape p s) :=
  V.learn P G p.rounds (s*p.rounds) t.2 (init t.1)

theorem simulator_size [∀ n, Nonempty (A n)]
    (hp : Scale p) (hG : GenSize p G) (hs : Poly s)
    (hq : Narrow Q) {P : ∀ n, X n → Public (p n)} (hP : Gets S (pub p) P)
    (hfmt : ∀ n x, format (p n) (P n x))
    {V : ∀ n, X n → Plan (p n) (A n)} (hv : ReadsPlan S p Q V)
    {init : ∀ n, X n → B n → A n}
    (hi : ∀ u : ∀ n, X n → B n, Gets S R u →
      Gets S Q (fun n x => init n x (u n x)))
    {t : ∀ n, X n → B n × TrainingTape (p n) (s n)}
    (ht : Gets S (Circuit.pair R (training p s)) t) :
    Gets S (opt Q) (fun n x => simulator (V n x) (P n x) (G n) (s n) (init n x) (t n x)) :=
  hv.learn hp hG hP hfmt hq hp.rounds (hs.mul hp.rounds) ht.snd (hi _ ht.fst)

structure LearningCost (E : ∀ n, Learning (p n))
    (Q : Ports fun n => (E n).A) (R : Ports fun n => (E n).R) : Prop where
  narrow : Narrow Q
  fair : Fair R
  init : Gets R Q fun n => (E n).init
  plan : ∀ {X : ℕ → Type} {S : Ports X}, ReadsPlan S p Q (fun n _ => (E n).V)
  terminal : ∃ w : ℕ → ℕ, Poly w ∧ ∃ F : ∀ n, Option (E n).A → Vec (w n) → Bool,
    Cheap (Circuit.pair (opt Q) (raw w)) (fun n x => F n x.1 x.2) ∧
    ∀ n, respect (F n) (E n).T (E n).fail

namespace LearningCost
variable {E : ∀ n, Learning (p n)}
variable {Q : Ports fun n => (E n).A} {R : Ports fun n => (E n).R}

theorem inhabitants (E : ∀ n, Learning (p n)) : ∀ n, Nonempty (E n).A :=
  fun n => ⟨(E n).init (Classical.choice (E n).inh)⟩

theorem cost (H : LearningCost E Q R) (hp : Scale p) (hs : Poly s) (hG : GenSize p G) :
    Fair (Circuit.pair R (training p s)) ∧
    Gets (Circuit.pair R (training p s)) (opt Q)
      (fun n => (E n).simulate (G n) (s n)) := by
  have : ∀ n, Nonempty (E n).A := inhabitants E
  have h := Gets.input (Circuit.pair R (training p s))
  exact ⟨H.fair.product ((hp.fair_batch hp.rounds).table (hs.mul hp.rounds)),
    H.plan.learn hp hG (Gets.fixed (fun n => (E n).P))
      (fun n _ => (E n).valid.1) H.narrow hp.rounds (hs.mul hp.rounds)
      h.snd (H.init.comp h.fst)⟩

theorem testable (H : LearningCost E Q R) (hp : Scale p) (hs : Poly s) (hG : GenSize p G)
    (a : ∀ n, (E n).Advice (s n)) :
    Testable (pad p) (fun n => (E n).localTest (G n) (s n) (a n)) := by
  have : ∀ n, Nonempty (E n).A := inhabitants E
  obtain ⟨w,hw,F,hF,hf⟩ := H.terminal
  have h := advised hp hG (hs.mul hp.rounds) hp.rounds (fun n => rounds_pos (p n))
    H.narrow (Fair.raw hw) (V:=fun n => (E n).V) H.plan
    (fun n => (E n).P) (fun n => (E n).valid.1) (fun n => (E n).x)
    (F:=F) hF (T:=fun n => (E n).T) (fail:=fun n => (E n).fail) hf a
  convert h using 1
  funext n
  cases a n <;> rfl

end LearningCost

theorem sequential_privacy {g : ∀ n, BitGen (level n)}
    (hg : OneSize level g) (hs : Secure g)
    {s : ℕ → ℕ} (hm : Poly s)
    {E : ∀ n, Learning (level n)}
    {Q : Ports fun n => (E n).A} {R : Ports fun n => (E n).R}
    (H : LearningCost E Q R) :
    Fair (Circuit.pair R (training level s)) ∧
    Gets (Circuit.pair R (training level s)) (opt Q)
      (fun n => (E n).simulate (expanded g n) (s n)) ∧
    Negligible (fun n => ((E n).diff (expanded g n) (s n) : ℝ)) := by
  have hG := hg.stretch levels
  have hc := H.cost levels hm hG
  refine ⟨hc.1,hc.2,?_⟩
  obtain ⟨a,U,hf,_,hr⟩ := learning_reduction g E hm
  exact hr (hs _ ((H.testable levels hm hG a).focus levels hg hf))

end SSEID.Circuit
end
