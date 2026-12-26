import Paper.EulerDigits
import Paper.TorusRead

/-! # Euler coefficients are the unique exponents in the truncated unit product -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Euler
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open Symbols (plus plus_mul)
open Residues Finset
variable {m n i j l : ℕ}
variable {x y z : A m}
open scoped Fin.CommRing Fin.NatCast
variable (h : 0 < m)

open TriangleSymbol Sorting

def units (m : ℕ) : P m →+ Additive (A m)ˣ where
  toFun a := Additive.ofMul (seriesUnit (1-a.val) (h:=Nat.succ_pos m)
    (by rw [map_sub,a.clean,map_one,sub_zero]))
  map_zero' := by
    apply Additive.toMul.injective
    exact Units.ext (show 1-(0:P m).val=1 by simp)
  map_add' a b := by
    apply Additive.toMul.injective
    apply Units.ext
    change 1-(a+b).val=(1-a.val)*(1-b.val)
    rw [Part.val_add,plus,one_mul];ring

theorem units_val (a : P m) : ((units m a).toMul : A m)=1-a.val := rfl

theorem units_injective : Function.Injective (units m) := by
  intro a b w
  have t := congrArg (fun z : Additive (A m)ˣ => (z.toMul:A m)) w
  change 1-a.val=1-b.val at t
  exact Part.ext (sub_right_injective t)

theorem units_basis (i : Fin m) :
    (units m (basis 1 i)).toMul=zeta (Nat.succ_pos m) (i.val+1) := by
  apply Units.ext
  rw [units_val,zeta_val _ (Nat.succ_pos _)]
  rfl

theorem product (c : Fin m → ℤ) :
    (units m (generate 1 c)).toMul=∏ i : Fin m, zeta (Nat.succ_pos m) (i.val+1)^c i := by
  change (units m (∑ i, c i • basis 1 i)).toMul=_
  rw [map_sum]
  change (∏ i, (units m (c i • basis 1 i)).toMul)=_
  apply prod_congr rfl
  intro i _
  rw [map_zsmul,← units_basis]
  rfl

theorem euler (a : P m) (c : Fin m → ℤ) :
    (units m a).toMul=(∏ i : Fin m, zeta (Nat.succ_pos m) (i.val+1)^c i) ↔
      coord 1 a=c := by
  rw [← product]
  constructor
  · intro w
    have v := units_injective (Additive.toMul.injective w)
    rw [v]
    exact (AddEquiv.ofBijective _ (bijective (1:A m))).symm_apply_apply _
  rintro rfl
  rw [represent]

end WilliamsSSE.Paper.Euler
end
