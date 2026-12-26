import Paper.ClearingConverse

/-! # The stationary group for any positive period -/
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

theorem reperiod (_hq : 0 < q) (hm : 0 < m) :
    GroupRow A q π x → GroupRow A m π x := by
  rintro ⟨d,a,e⟩
  exact ⟨d,q*a,e.later (Nat.le_mul_of_pos_left _ hm)⟩

theorem Map.reperiod (h : Map A B r s q π ρ X) (hq : 0 < q) (hm : 0 < m) :
    Map A B r s m π ρ X :=
  ⟨h.project,h.range,h.comm,fun x e =>
    Clearing.reperiod hq hm (h.integral x (Clearing.reperiod hm hq e)),h.filter⟩

theorem Iso.reperiod (h : Iso A B r s q π ρ X W) (hq : 0 < q) (hm : 0 < m) :
    Iso A B r s m π ρ X W :=
  ⟨h.forward.reperiod hq hm,h.reverse.reperiod hq hm,h.left,h.right⟩

theorem Nonnegative.switch (h : Nonnegative A B q X W a b)
    (l : m*n=q*a) (t : m*k=q*b) :
    Nonnegative A B m X W n k := by
  obtain ⟨U,V,e,f,g⟩ := h
  refine ⟨U,V,?_,?_,?_⟩
  · rw [Reads,l]; exact e
  · rw [Reads,t]; exact f
  · rw [Nat.mul_add,l,t,← Nat.mul_add]; exact g

theorem Nonnegative.later (h : Nonnegative A B q X W a b)
    (f : Iso A B r s q π ρ X W) (ea : a ≤ m) (eb : b ≤ n) :
    Nonnegative A B q X W m n := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le ea
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le eb
  obtain ⟨U,V,e,u,g⟩ := h
  have y := (lag_equations.mpr g).delay (q*c) (q*d)
  refine ⟨A^(q*c)*U,B^(q*d)*V,?_,?_,lag_equations.mp ?_⟩
  · rw [ints_mul,ints_pow]; exact e.later f.forward _
  · rw [ints_mul,ints_pow]; exact u.later f.reverse _
  · rw [ints_mul,ints_mul,ints_pow,ints_pow,
      show q*(a+c+(b+d)) = q*c+q*d+q*(a+b) by ring]
    exact y

end WilliamsSSE.Paper.Clearing
end
