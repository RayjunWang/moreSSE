import Paper.Distinguisher

/-!
# Circuit implementation of an advised test at a trial slot
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit
open Rates Binding Protocol Game Codec
open scoped Classical

variable {A X B : ℕ → Type} {p : ℕ → Params} {S : Ports X} {Q : Ports A} {R : Ports B}
variable {G : ∀ n, Generator (p n)} {P : ∀ n, X n → Public (p n)}
variable {m j cap : ℕ → ℕ} {N : ∀ n, X n → Node (p n) (A n)}
variable {z : ∀ n, X n → Share (p n)} {u : ∀ n, X n → Pad (p n)}

theorem ReadsNode.retry (H : ReadsNode S p Q N)
    (C : Session S p G P (fun n x => (N n x).D)) (hq : Narrow Q)
    (hm : Poly m) {t : ∀ n, X n → Coins (p n) × Batch (p n) (m n)}
    (hz : Gets S (share p) z) (hu : Gets S (pad p) u)
    (ht : Gets S (Circuit.pair (coins p) (batch p m)) t)
    (i : ℕ → Fin 4) (b : ℕ → Bool) :
    Gets S (opt Q) (fun n x => (N n x).retry (P n x) (G n) (z n x)
      (i n) (b n) (m n) (u n x) (t n x)) := by
  have hf := C.hybridFrame (fun n => position (i n)) b hz ht.fst hu
  have hl := Gets.labelEq (Gets.fixed i) (H.askLabel hf.fst)
  exact Gets.ite hq.opt hl (H.keep C.scale hf).some (H.sample C hq hm ht.snd)

def draws (p : ℕ → Params) (a : ∀ n, Plan.Slot (A n) (j n) (cap n)) (R : Ports B) :
    Ports (fun n => Plan.Draw (p n) (a n) (B n)) :=
  Circuit.pair (Circuit.pair (coins p) (batch p (fun n => (a n).2.2.1.val)))
    (Circuit.pair (tape (fun n => (a n).2.1.val) (batch p cap)) R)

theorem Fair.draws (hp : Scale p) (hj : Poly j) (hc : Poly cap)
    (a : ∀ n, Plan.Slot (A n) (j n) (cap n)) (hr : Fair R) :
    Fair (Circuit.draws p a R) :=
  (hp.fair_coins.product (hp.fair_batch (hc.of_bound fun n => (a n).2.2.1.isLt.le))).product
    (((hp.fair_batch hc).table (hj.of_bound fun n => (a n).2.1.isLt.le)).product hr)

theorem Cheap.apply {a : ∀ n, X n → A n} {u : ∀ n, A n → Bool}
    (h : Cheap Q u) (ha : Gets S Q a) : Cheap S (fun n x => u n (a n x)) :=
  (h.get.comp ha).probe (b:=fun _ => id) (fun _ => rfl)

theorem ReadsPlan.atSlot [∀ n, Nonempty (A n)]
    {V : ∀ n, X n → Plan (p n) (A n)} (H : ReadsPlan S p Q V)
    (hp : Scale p) (hG : GenSize p G)
    (hP : Gets S (pub p) P) (hfmt : ∀ n x, format (p n) (P n x))
    (hq : Narrow Q) (hj : Poly j) (hc : Poly cap)
    (a : ∀ n, Plan.Slot (A n) (j n) (cap n))
    {F : ∀ n, Option (A n) → B n → Bool}
    (hF : Cheap (Circuit.pair (opt Q) R) (fun n x => F n x.1 x.2))
    {t : ∀ n, X n → Plan.Draw (p n) (a n) (B n)}
    (hz : Gets S (share p) z) (hu : Gets S (pad p) u)
    (ht : Gets S (draws p a R) t) :
    Cheap S (fun n x =>
      (V n x).decidePad (P n x) (G n) (z n x) (a n) (F n) (u n x) (t n x)) := by
  have he := Easy.given (T:=S) (S:=S) fun _ => Set.Subset.rfl
  have ha := Gets.fixed (S:=S) (Q:=Q) (fun n => (a n).1)
  have HN := H.atNode ha
  have hret := HN.retry ⟨hp,hG,hP,hfmt,HN.string⟩ hq
    (hc.of_bound (t:=fun n => (a n).2.2.1.val) fun n => (a n).2.2.1.isLt.le)
    hz hu ht.fst (fun n => (a n).2.2.2.1) (fun n => (a n).2.2.2.2)
  have hk := hret.bind (k:=fun n x =>
      (V n x).learn (P n x) (G n) (cap n) (a n).2.1.val (t n x).2.1)
    hq hq (fun _ h => H.learn hp hG hP hfmt hq hc
      (hj.of_bound (t:=fun n => (a n).2.1.val) fun n => (a n).2.1.isLt.le)
      ht.snd.fst h)
  have hf := hF.apply (hk.paired ht.snd.snd)
  apply (Cheap.mux (H.enable he ha) (Cheap.const (fun _ => false)) hf).congr
  intro n x
  rcases hstep : (V n x).step (a n).1 with b|v <;>
    simp [Plan.decidePad,liveNode,hstep]

theorem ReadsProver.tail [∀ n, Nonempty (A n)]
    {C : ∀ n, X n → Prover (p n) (A n)} (H : ReadsProver S p Q C)
    (hp : Scale p) (hG : GenSize p G)
    (hP : Gets S (pub p) P) (hfmt : ∀ n x, format (p n) (P n x))
    (hq : Narrow Q) (hm : Poly m) {t : ∀ n, X n → FinalTape (p n) (m n)}
    (ht : Gets S (finalCoins p m) t)
    {a : ∀ n, X n → Option (A n)} (ha : Gets S (opt Q) a) :
    Cheap S (fun n x =>
      (C n x).acceptTail (P n x) (G n) (m n) (a n x) (t n x)) := by
  have g := ha.defaulted hq (fun n => Classical.choice (inferInstance : Nonempty (A n)))
  have h := H.verifyFinal hq hp hG hP hfmt hm ht g
  apply (Cheap.gate (· && ·) ha.tag h).congr
  intro n x
  cases ho : a n x <;> simp [Prover.acceptTail,ho]

end SSEID.Circuit
end
