import Paper.OrderDecision
import Paper.CornerBasis
import Paper.FormsOrder

/-! # Choosing the integer denominator and table bounds -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.OrderLocalization
open WilliamsSSE.Order Corner Module
variable {E : Type} [Ring E] [Algebra ℚ E] {Λ : Subring E} {z e f : E}
  {s d r n : ℕ} {o : Basis (Fin s) ℚ E}
  {b : Basis (Fin n) ℚ (part e)} {c : Basis (Fin n) ℚ (part f)}

def denom (v : Fin s → ℚ) := ∏ i, (v i).den

theorem denom_pos (v : Fin s → ℚ) : 0 < denom v :=
  Finset.prod_pos (fun _ _ => Rat.den_pos _)

theorem clearing (u : Forms.Integral Λ.toAddSubgroup o) (y : E) :
    (denom (o.repr y):ℚ) • y ∈ Λ := by
  apply Local.point u
  intro i
  obtain ⟨m,h⟩ := Finset.dvd_prod_of_mem (fun j => (o.repr y j).den) (Finset.mem_univ i)
  change denom (o.repr y) = (o.repr y i).den*m at h
  let q := o.repr y i
  have t : (q.num:ℚ) = q * q.den :=
    (div_eq_iff (by exact_mod_cast q.den_ne_zero)).mp (Rat.num_div_den q)
  refine ⟨q.num*m,?_⟩
  rw [map_smul,Finsupp.smul_apply,smul_eq_mul,h,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,t]
  unfold q
  ring

def height {ι : Type} [Fintype ι] (v : ι → ℚ) :=
  Finset.univ.sup (fun i => ⌈|v i|⌉₊)

theorem height_spec {ι : Type} [Fintype ι] (v : ι → ℚ) (i : ι) :
    |v i| ≤ (height v:ℚ) :=
  (Nat.le_ceil _).trans (Nat.cast_le.mpr (Finset.le_sup
    (f:=fun j => ⌈|v j|⌉₊) (Finset.mem_univ i)))

def table (o : Basis (Fin s) ℚ E) (i : Fin s × Fin s × Fin s) :=
  o.repr (o i.1 * o i.2.1) i.2.2

theorem product (o : Basis (Fin s) ℚ E) : Forms.ProductBound o (height (table o)) :=
  fun i j k => height_spec (table o) (i,j,k)

theorem limited_auto (o : Basis (Fin s) ℚ E) (x : E) : limited o (height (o.repr x)) x :=
  height_spec (o.repr x)

end WilliamsSSE.Paper.OrderLocalization
end
