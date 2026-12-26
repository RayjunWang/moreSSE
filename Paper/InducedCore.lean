import Paper.Induced
import Paper.Arrow

/-! # The specified transport is retained in the generator calculation -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Decoration
open Williams Williams.Rounding Williams.Crossing Williams.Restriction.Truncation Matrix
open Williams.PositiveDelay WilliamsSSE.Bridge
open Action Subdivision Rounding.Hub PowerSeries
variable {I J K M Λ : Type} {k n m r N : ℕ} [AddCommGroup M] [Module Z M]
  {A : Matrix I I ℕ} {B : Matrix J J ℕ} {C : Matrix K K ℕ}
  {g : I → M} {f : J → M} {x : K → M}
  {α : Fin m ≃ I} {β : Fin n ≃ J} {γ : Fin r ≃ K}
  {u : Periods.Moves (number A α) (number B β)} {v : Periods.Moves (number B β) (number C γ)}
variable [Fintype I] [Fintype J] [Fintype K]

variable {L R A₀ B₀ : Matrix I I S} {C : Matrix I J ℕ} {U : Matrix J J S}
variable [DecidableEq I]
theorem Induced.cores (p : Valid A₀) (q : Valid B₀)
    (g : Generates A₀ C) (l : FiniteM L) (r : FiniteM R) (e : L*A₀=B₀*R)
    (act : L*constM C = constM C*U) (x : Expansion (code A₀)) (y : Expansion (code B₀))
    {α : Fin n ≃ I ⊕ x.R} {β : Fin m ≃ I ⊕ y.R} {u : Periods.Moves (number y.graph β) (number x.graph α)}
    (h : Induced x.graph y.graph (first I x.R*C) (first I y.R*C) U α β u) :
    Induced x.graph y.graph (first I x.R) (first I y.R) L α β u := by
  obtain ⟨_,n,P,w,v⟩ := h
  refine ⟨l,n,P,w,?_⟩
  apply g.ext
  · rw [Matrix.smul_mul,← constM_mul,Matrix.mul_assoc P,Matrix.mul_assoc (constM _),
      act,← Matrix.mul_assoc (constM _),← constM_mul]
    exact v
  · have a := (((core_relation p x).along w.word).shift n)
    have b := (core_relation q y).right r
    rw [Matrix.mul_zero,smul_zero,← Matrix.mul_assoc,← constM_mul,← Matrix.smul_mul] at a
    rw [Matrix.zero_mul] at b
    rw [Matrix.mul_assoc (constM _),e,← Matrix.mul_assoc (constM _)]
    exact a.trans b.symm

end WilliamsSSE.Paper.Decoration
end
