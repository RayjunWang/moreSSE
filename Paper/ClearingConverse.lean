import Paper.ClearingOrigin

/-! # From a supported signed lag to the rational isomorphism -/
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

theorem converse (u : Base A r q π) (v : Base B s q ρ)
    (h : Linear.Pair A B r s q Z Y k) :
    ∃ W, Iso A B r s q π ρ (π * rat Z) W := by
  let n := max (StableOrder.length I) (StableOrder.length J)
  have d : n ≤ q*n := Nat.le_mul_of_pos_left _ u.order
  have i := (le_max_left (StableOrder.length I) (StableOrder.length J)).trans d
  have j := (le_max_right (StableOrder.length I) (StableOrder.length J)).trans d
  obtain ⟨X,f,a⟩ := descend u v h.lag.forward h.along i j 0
  rw [zero_add] at a
  obtain ⟨W,g,b⟩ := descend v u h.lag.reverse h.across j i k
  have e := h.lag.delay (q*n) (q*n)
  have l : q*n + q*n + q*k = q*(n+(k+n)) := by ring
  have l' : q*n + q*n + q*k = q*(k+n+n) := by ring
  rw [← original u v h.lag.forward f a]
  refine ⟨W,f,g,multiply u a b ?_ ?_ g,multiply v b a ?_ ?_ f⟩
  · rw [← l]; omega
  · rw [← l]; exact e.first
  · rw [← l']; omega
  · rw [← l']; exact e.second

theorem from_lag (u : Base A r q π) (v : Base B s q ρ)
    (h : Lag A B U V (q*k)) (l : Williams.PositiveDelay.Allowed r s (ints U))
    (t : Williams.PositiveDelay.Allowed s r (ints V)) :
    ∃ W, Iso A B r s q π ρ (π * rat (ints U)) W ∧
      ∀ x, Stable π x → x ᵥ* (π * rat (ints U)) = x ᵥ* rat (ints U) := by
  obtain ⟨W,f⟩ := converse u v (k := k) ⟨lag_equations.mpr h,l,t⟩
  exact ⟨W,f,fun x hx => by rw [← vecMul_vecMul,show x ᵥ* π=x from hx]⟩

end WilliamsSSE.Paper.Clearing
end
