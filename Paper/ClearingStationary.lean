import Paper.ClearingUpsets

/-! # Stable row spaces, upsets and the localized stationary groups -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Clearing
open Williams.PositiveDelay Williams.Components Matrix
variable {I J P : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {A : Matrix I I ℕ} {B : Matrix J J ℕ} {U : Matrix I J ℕ} {V : Matrix J I ℕ}
  {C : Matrix I I ℤ} {D : Matrix J J ℤ} {Z : Matrix I J ℤ} {Y : Matrix J I ℤ}
  {q k n m a b d : ℕ}
variable [PartialOrder P] {r : I → P} {s : J → P}
  {E : Type} [Fintype E] {l : E → P}
  {π : Matrix I I ℚ} {ρ : Matrix J J ℚ}
  {X : Matrix I J ℚ} {W : Matrix J I ℚ}
  {x : I → ℚ}

open StableOrder

/-- Right multiplication by π is the Fitting projection. We express
the stable space by its fixed rows. -/
structure Base (A : Matrix I I ℕ) (r : I → P) (q : ℕ) (π : Matrix I I ℚ) : Prop where
  order : 0 < q
  labels : Linear.Frame A r q
  witness : ∃ T : Filtered.algebra (ints A) r,
    Projection (period labels.fills.supp) T (StableOrder.length I) ∧ T.val = π

theorem Base.fitting (u : Base A r q π) :
    RangeAt (step A) π (StableOrder.length I) := by
  obtain ⟨p,e,rfl⟩ := u.witness
  exact e.matrix u.order

theorem Base.support (u : Base A r q π) : Supports r r π := by
  obtain ⟨p,_,rfl⟩ := u.witness
  exact p.property.2

def Stable (π : Matrix I I ℚ) (x : I → ℚ) := x ᵥ* π = x

def GroupRow (A : Matrix I I ℕ) (q : ℕ) (π : Matrix I I ℚ) (x : I → ℚ) : Prop :=
  Stable π x ∧ ∃ n : ℕ, Integral (x ᵥ* step A ^ (q*n))

theorem build (hq : 0 < q) (u : Linear.Frame A r q) :
    ∃ π, Base A r q π := by
  obtain ⟨p,e⟩ := choose_projection u.fills.supp
  exact ⟨p.val,hq,u,p,e,rfl⟩

theorem Base.hits (u : Base A r q π) (e : StableOrder.length I ≤ n) :
    π * step A^n = step A^n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le e
  rw [pow_add,← Matrix.mul_assoc,u.fitting.fixed]

theorem Base.image (u : Base A r q π) :
    Stable π x ↔ ∃ y, y ᵥ* step A ^ StableOrder.length I = x := by
  constructor
  · intro h
    obtain ⟨T,e⟩ := u.fitting.part
    exact ⟨x ᵥ* T,by rw [vecMul_vecMul,← e]; exact h⟩
  · rintro ⟨y,rfl⟩
    rw [Stable,vecMul_vecMul,u.fitting.right]

theorem Base.rows (u : Base A r q π) (i : I) : GroupRow A q π (rowOf π i) := by
  have k : StableOrder.length I ≤ q * StableOrder.length I :=
    Nat.le_mul_of_pos_left _ u.order
  refine ⟨?_,StableOrder.length I,?_⟩
  · rw [Stable,← row_mul,u.fitting.idem]
  · rw [← row_mul,u.hits k,step,← rat_pow]
    exact Integral.of_rat _ _

end WilliamsSSE.Paper.Clearing
end
