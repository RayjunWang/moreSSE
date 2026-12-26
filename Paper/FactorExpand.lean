import Paper.FactorRail

/-! # Moving between a compact companion and the common comparison size -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Factorial
open Williams WilliamsSSE.Bridge Polynomial
open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Symbols
variable {N n j m k : ℕ} {u v z : Z} {R : Type} [CommRing R]
variable (a : SG.Vector N)
open Williams.PositiveDelay
variable {i d h : ℕ}

open Matrix Williams.StationaryTriangles
variable {M : Type} [AddCommGroup M] [Module Z M]
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {K : Type} [Semiring K]
open Williams.Components Williams.Subdivision
variable {G : ℕ → Matrix I I ℕ}

def deck (m : ℕ) (I : Type) : I ⊕ Hall m I ≃ Deck m I where
  toFun := Sum.elim (fun i => (0,i)) (fun x => (x.1.succ,x.2))
  invFun := fun x => Fin.cases (.inl x.2) (fun i => .inr (i,x.2)) x.1
  left_inv := by
    rintro (i|⟨i,r⟩) <;> simp
  right_inv := by
    rintro ⟨i,r⟩
    cases i using Fin.cases <;> simp

theorem deck_graph (h : ∀ n, m < n → G n = 0) :
    (expansion h).graph = (compact m G).submatrix (deck m I) (deck m I) := by
  ext i j
  rcases i with i|⟨i,r⟩ <;> rcases j with j|⟨j,s⟩
  · exact (compact_home G 0 i j).symm
  · change access m I 0 i (j,s) = compact m G (0,i) (j.succ,s)
    rw [compact_next]
    have y : (0 : Fin (m+1)) = j.castSucc ↔ 0 = j.val := Fin.ext_iff
    simp only [y,access,of_apply]
  · exact (compact_home G i.succ r j).symm
  change rail m I (i,r) (j,s) = compact m G (i.succ,r) (j.succ,s)
  have y : i.succ = j.castSucc ↔ i.val+1 = j.val := Fin.ext_iff
  simp only [compact_next,y,rail,access,of_apply]

omit [DecidableEq J] in
theorem reorder (e : J ≃ I) (A : Matrix I I ℕ) :
    Subdivision.SSE A (A.submatrix e e) := by
  obtain ⟨_,_,w,_⟩ := Phase.renumber_route e A (fun _ => (0:Z))
  exact w.sse

theorem enlarged (hn : 0 < N) {H : ℕ} (h : Delay.Fits H (diagram a))
    (o : Fin m ≃ Delay.Site H Slot) :
    ∃ A : Signed.Mat m m, Subdivision.SSE (system a) A ∧
      ints A = (Delay.companion H (diagram a)).submatrix o o := by
  have r := reads a hn
  have e := r.small h
  let y := Phase.Rail.station e
  let g := (Phase.Rail.space H Slot).symm
  have l := reorder (deck (span N) Slot) (system a)
  have s : ∀ n, span N < n → returns a n = 0 := fun _ t => blank a hn (.inr t)
  rw [system,← deck_graph s] at l
  exact ⟨_,((l.join ((expansion s).same y)).join (reorder g y.graph)).join
    (reorder o (y.graph.submatrix g g)),congrArg (fun A => A.submatrix o o)
      (Phase.Rail.home_graph r e)⟩

end WilliamsSSE.Paper.Factorial
end
