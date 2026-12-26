import Paper.FinalScan

/-!
# Circuit cost of the capped extractor and the final verification test

The output circuit can be built for any polynomial factor width.
A valid answer fits in b bits per entry, so the b-bit circuit retains
every successful outcome of the word procedure.
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit
open Rates Binding Codec Protocol
open scoped Classical

def answerBits (p : ℕ → Params) (v : ℕ → ℕ) := opt (factors p v)
def tracker {A : ℕ → Type} (p : ℕ → Params) (Q : Ports A) (v : ℕ → ℕ) :=
  Circuit.pair (opt Q) (answerBits p v)

variable {A X : ℕ → Type} {p : ℕ → Params} {S : Ports X} {Q : Ports A}
variable {C : ∀ n, X n → Prover (p n) (A n)}
variable {G : ∀ n, Generator (p n)} {P : ∀ n, X n → Public (p n)}
variable {D : ∀ n, X n → VerifierString (p n)} {a : ∀ n, X n → A n}
variable {m v : ℕ → ℕ}

namespace ReadsProver
variable [∀ n, Nonempty (A n)] (H : ReadsProver S p Q C)
variable (V : Session S p G P D) (hq : Narrow Q)

include H V hq

theorem main {e : ∀ n, X n → Fin 4} (he : Gets S label e) (ha : Gets S Q a) :
    Gets S (opt Q) (fun n x =>
      mainNext (C n x) (P n x) (G n) (D n x) (e n x) (a n x)) := by
  apply (H.accepted V hq ha he).map (V.scale.narrow_reply.duo hq) hq
  exact fun _ h => h.snd

theorem follow {e : ∀ n, X n → Fin 4} {y : ∀ n, X n → Track (p n) (A n)}
    (hv : Poly v) (he : Gets S label e) (hy : Gets S (tracker p Q v) y) :
    Gets S (tracker p Q v) (fun n x =>
      searchNext (C n x) (P n x) (G n) (D n x) (e n x) (y n x)) := by
  have ht := hq.opt.duo (V.scale.narrow_factors hv).opt
  unfold searchNext
  apply hy.fst.casesOpt hq ht hy
  intro b hb
  apply Gets.ite ht (H.covered V hq hb)
  · exact (Gets.fixed _).paired (H.propose V hq hv hb).some
  · exact (H.main V hq he hb).paired (Gets.fixed _)

theorem finish {u : ∀ n, X n → Fin (m n) → Fin 4}
    (hm : Poly m) (hu : Gets S (tape m label) u) (ha : Gets S Q a) :
    Cheap S (fun n x => (C n x).finish (P n x) (G n) (D n x) (m n) (u n x) (a n x)) := by
  have h := Gets.scanTape (fun n x => checkNext (C n x) (P n x) (G n) (D n x))
    hm (fun _ => 0) hu ha.some
  have hcheck := h (fun T e b c hb hc => hc.bind hq hq
    (k:=fun n x => mainNext (C n x) (P n x) (G n) (D n x) (b n x))
    (fun _ h => (H.during e).main (V.during e) hq hb h))
  apply (hcheck.probe (b:=fun _ => Option.isSome) (fun _ => .inl rfl)).congr
  exact fun _ _ => check_law ..

theorem acquire {u : ∀ n, X n → Fin (m n) → Fin 4}
    (hm : Poly m) (hv : Poly v) (hu : Gets S (tape m label) u) (ha : Gets S Q a) :
    Gets S (answerBits p v) (fun n x =>
      (C n x).obtainWord (P n x) (G n) (D n x) (m n) (u n x) (a n x)) := by
  have hi : Gets S (tracker p Q v) (fun n x => (some (a n x),none)) :=
    ha.some.paired (Gets.fixed _)
  have h := Gets.scanTape (fun n x => searchNext (C n x) (P n x) (G n) (D n x))
    hm (fun _ => 0) hu hi
  have hh := h fun _ e _ _ hb hc => (H.during e).follow (V.during e) hq hv hb hc
  exact hh.snd.congr fun _ _ => search_law ..

omit V in
theorem verifyFinal (hp : Scale p) (hG : GenSize p G)
    (hP : Gets S (pub p) P) (hfmt : ∀ n x, format (p n) (P n x))
    (hm : Poly m) {t : ∀ n, X n → FinalTape (p n) (m n)}
    (ht : Gets S (finalCoins p m) t) (ha : Gets S Q a) :
    Cheap S (fun n x => (C n x).finalCheck (P n x) (G n) (m n) (a n x) (t n x)) :=
  H.finish ⟨hp,hG,hP,hfmt,ht.fst⟩ hq hm ht.snd
    (H.start (Easy.given fun _ => Set.Subset.rfl) ht.fst ha)

omit V in
theorem extractFinal (hp : Scale p) (hG : GenSize p G)
    (hP : Gets S (pub p) P) (hfmt : ∀ n x, format (p n) (P n x))
    (hm : Poly m) (hv : Poly v) {t : ∀ n, X n → FinalTape (p n) (m n)}
    (ht : Gets S (finalCoins p m) t) (ha : Gets S Q a) :
    Gets S (answerBits p v) (fun n x =>
      (C n x).extractWord (P n x) (G n) (m n) (a n x) (t n x)) :=
  H.acquire ⟨hp,hG,hP,hfmt,ht.fst⟩ hq hm hv ht.snd
    (H.start (Easy.given fun _ => Set.Subset.rfl) ht.fst ha)

end ReadsProver
end SSEID.Circuit
end
