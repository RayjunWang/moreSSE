import Paper.AdviceCost

/-!
# Active identification from sampler hardness and one-bit pseudorandomness

The chosen advice consists of a single key seed and a trial slot.
Their maxima precede the fresh distinguishing sample. A missing slot
is the zero test. All costs for the reduction are derived here.
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit
open Rates Binding Codec Protocol Game Stretch
open scoped Classical

namespace ActiveCost
variable {p : ℕ → Params} {s : ℕ → ℕ} {G : ∀ n, Generator (p n)}
variable {E : ∀ n, Attempt (p n)}
variable {Q : Ports fun n => (E n).A} {R : Ports fun n => (E n).R}

theorem testable (H : ActiveCost E Q R) (hp : Scale p) (hs : Poly s)
    (hG : GenSize p G) (a : ∀ n, (E n).Advice (s n)) :
    Testable (pad p) (fun n => (E n).localTest (G n) (s n) (a n)) := by
  have : ∀ n, Nonempty (E n).A := inhabitants E
  let r := fun n => ((a n).map Prod.fst).getD (0 : Enrollment.Seed (p n))
  let P := fun n => Adversary.publicKey (p n) (r n)
  let z := fun n => Adversary.secret (p n) (r n)
  let V := fun n => (E n).C.train (P n)
  let F := fun n => ((E n).C.finalStage (P n)).acceptTail (P n) (G n) (p n).rounds
  let T := fun n => (E n).C.finalTest (G n) (P n)
  have hfmt (n : ℕ) : format (p n) (P n) := (key_statement _ _).1
  have hF : Cheap (Circuit.pair (opt Q) (finalCoins p (Rounds p)))
      (fun n x => F n x.1 x.2) := by
    have hi := Gets.input (Circuit.pair (opt Q) (finalCoins p (Rounds p)))
    have hk := Gets.fixed (S:=Circuit.pair (opt Q) (finalCoins p (Rounds p))) (Q:=pub p) P
    have hc := H.finalStage hk (fun n _ => hfmt n)
    exact hc.tail hp hG hk (fun n _ => hfmt n) H.narrow hp.rounds hi.snd hi.fst
  have h := advised hp hG (hs.mul hp.rounds) hp.rounds (fun n => rounds_pos (p n))
    H.narrow (hp.fair_final hp.rounds) (V:=V)
    (fun {_} {_} => H.plan (Gets.fixed P) (fun n _ => hfmt n)) P hfmt z
    (F:=F) hF (T:=T) (fail:=fun _ => 0)
    (fun n => ((E n).C.finalStage (P n)).respect_tail _ _ _)
    (fun n => (a n).map Prod.snd)
  convert h using 1
  funext n
  dsimp only [P,r,V,T,z]
  cases a n with
  | none => rfl
  | some k => obtain ⟨_,_⟩ := k; rfl

end ActiveCost

def expanded (g : ∀ n, BitGen (level n)) :=
  fun n => generator (level n) (g n)

theorem active_security {g : ∀ n, BitGen (level n)}
    (hw : HardSSE) (hg : OneSize level g) (hs : Secure g)
    {s : ℕ → ℕ} (hm : Poly s)
    {E : ∀ n, Attempt (level n)}
    {Q : Ports fun n => (E n).A} {R : Ports fun n => (E n).R}
    (H : ActiveCost E Q R) :
    Negligible (fun n => ((E n).win (expanded g n) (s n) : ℝ)) := by
  have hG := hg.stretch levels
  obtain ⟨a,U,hf,_,hr⟩ := active_reduction g E hm
  have hTest := (H.testable levels hm hG a).focus levels hg hf
  have hw' := hw.word H hm hG
  simp only [Adversary.public_law] at hw'
  by_contra h
  exact (hr h).elim (fun he => he hw') (fun he => he (hs U hTest))

end SSEID.Circuit
end
