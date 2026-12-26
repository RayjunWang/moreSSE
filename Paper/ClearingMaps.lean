import Paper.ClearingBack

/-! # Rational isomorphisms preserving the stationary groups and filters -/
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

/-- A rational map between stable spaces, written on ambient rows by first
applying the source projection. The last two fields test only stable rows. -/
structure Map (A : Matrix I I ℕ) (B : Matrix J J ℕ) (r : I → P) (s : J → P)
    (q : ℕ) (π : Matrix I I ℚ) (ρ : Matrix J J ℚ) (X : Matrix I J ℚ) : Prop where
  project : π*X = X
  range : X*ρ = X
  comm : step A * X = X * step B
  integral : ∀ x, GroupRow A q π x → GroupRow B q ρ (x ᵥ* X)
  filter : ∀ x, Stable π x → ∀ H, IsUpperSet H → Within r H x → Within s H (x ᵥ* X)

structure Iso (A : Matrix I I ℕ) (B : Matrix J J ℕ) (r : I → P) (s : J → P)
    (q : ℕ) (π : Matrix I I ℚ) (ρ : Matrix J J ℚ) (X : Matrix I J ℚ) (W : Matrix J I ℚ) :
    Prop where
  forward : Map A B r s q π ρ X
  reverse : Map B A s r q ρ π W
  left : X*W = π
  right : W*X = ρ

theorem move (e : step A * X = X * step B) (n : ℕ) :
    step A^n * X = X * step B^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,Matrix.one_mul,Matrix.mul_one]
  | succ n ih =>
    rw [pow_succ,Matrix.mul_assoc,e,← Matrix.mul_assoc,ih,Matrix.mul_assoc,pow_succ]

theorem Map.support (u : Base A r q π) (f : Map A B r s q π ρ X) : Supports r s X := by
  intro i j h
  have e := f.filter _ (u.rows i).1 (Set.Ici (r i)) (isUpperSet_Ici _) (u.support.principal i)
  rw [← row_mul,f.project] at e
  exact e j h

theorem Map.whole (u : Base A r q π) (f : Map A B r s q π ρ X) :
    ∃ N, ∀ a ≥ N, ∃ Z : Matrix I J ℤ, rat Z = X * step B ^ (q*a) := by
  apply eventual_rows
  intro i
  have h := (f.integral _ (u.rows i)).2
  rwa [← row_mul,f.project] at h

theorem Iso.swap (h : Iso A B r s q π ρ X W) : Iso B A s r q ρ π W X :=
  ⟨h.reverse,h.forward,h.right,h.left⟩

theorem Iso.invert (h : Iso A B r s q π ρ X W) (w : Stable π x) :
    (x ᵥ* X) ᵥ* W = x := by rw [vecMul_vecMul,h.left]; exact w

theorem Iso.surjective (h : Iso A B r s q π ρ X W) {y : J → ℚ} (w : GroupRow B q ρ y) :
    ∃ x, GroupRow A q π x ∧ x ᵥ* X = y :=
  ⟨_,h.reverse.integral _ w,h.swap.invert w.1⟩

end WilliamsSSE.Paper.Clearing
end
