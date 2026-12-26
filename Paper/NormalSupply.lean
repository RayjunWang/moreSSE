import Paper.NormalChanges

/-! # Short orbit multiplicities and the last permitted length -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Normalization
open Williams Williams.Rounding Williams.Crossing Williams.Rounding.Hub
open Marker Estimate Perron Duration Filter Timing
open scoped Topology
variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K]
  {s : Scale} {ν ρ R₀ h r R u a b L μ f : ℝ} {w z : Rounding.S}
  {n d m k l j p c N B T D : ℕ}
  {t : Pin I} {q : Pin J}

variable {l₀ l₁ : ℕ}


open Williams.PositiveDelay Bridge
variable {A : Matrix (Fin m) (Fin m) ℕ} {B₁ : Matrix (Fin n) (Fin n) ℕ}
  {P : Matrix (Fin m) (Option I) ℕ} {Q : Matrix (Fin n) (Option J) ℕ}
  {S U : Scalar}

variable {p₀ : Parameters t q m N l j h ν R₀ ρ}
  {X : Twin t q p₀.n l p₀.T p₀.B (2*p₀.p) (2*p₀.p) S U} {Y : Equipped X p₀.c}


/-- The indices of unit loops among the original (unpadded) marks. -/
def loopsAt (D : Duration.W K K) (a : ℕ) :=
  Finset.univ.filter fun i => atLen D a i i = 1

theorem short (Y : Equipped X p₀.c)
    (e : Action.Word A t.graph P) (a₀ : Ample l t)
    (d : ℕ) [NeZero d] (hd : d ≤ l) (hk : d < 2^p₀.T) :
    Periods.count d A = d * (loopsAt X.x.D d).card ∧
      ∀ i ∈ loopsAt X.x.D d,
        markedList (2^p₀.T) X.x.D Y.i (original i) = Polynomial.X^d := by
  have a := X.result
  have f := X.source.count_at a₀ a.source e a.layout d hk hd
  refine ⟨f.trans ?_,?_⟩
  · congr 1
    rw [Matrix.trace,loopsAt,Finset.card_filter]
    apply Finset.sum_congr rfl
    intro i _
    have q := a.layout.small _ hd hk i
    simp only [Matrix.diag_apply]
    split <;> omega
  intro i v
  exact a.layout.preset_hit Y.blank hk (Finset.mem_filter.mp v).2

theorem supply (e : Action.Word A t.graph P) (a₀ : Ample l t)
    (tail : SG.Tail A N) (Y : Equipped X p₀.c)
    (d : ℕ) (hd : N < d) (hk : d ≤ 2^p₀.T) :
    ∃ i, markedList (2^p₀.T) X.x.D Y.i i = Polynomial.X^d :=
  extend_above (X.source.above a₀ X.result.source e X.result.layout Y.blank tail) d hd hk

end WilliamsSSE.Paper.Normalization
end
