import Paper.EulerDivide

/-! # The signed integral formula for every relative Dennis–Stein symbol -/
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

theorem phi_formula (a : P m) :
    phi h a = ∑ j : Fin m, coord 1 a j • SG.rotation m (j.val+1) 1 := by
  rw [apply_sum (phi h) a]
  simp only [phi_basis]

theorem down_ok (a : Part y) : Permitted h (down m a.val) (down m y) :=
  Permitted.either.mpr (Or.inl ((down_ev h _).trans a.clean))

def symbols (y : A m) : Part y →+ SG.Vector m where
  toFun a := digit h (down m a.val) (down m y)
  map_zero' := by rw [Part.val_zero,map_zero,digit_zero]
  map_add' a b := by
    rw [Part.val_add,plus,map_add,map_mul,map_sub,map_one,map_mul,
      ← digit_plus (down_ok h a) (down_ok h b)]
    rfl

theorem symbol_basis (y : A m) (i : Fin m) :
    symbols h y (basis y i) = -((i.val+1 : ℕ) • phi h (Part.weigh y (basis y i))) := by
  change digit h (down m (basis y i).val) (down m y)=_
  rw [digit_skew (down_ok h _)]
  change -digit h (down m y) (down m (T m^(i.val+1)))=_
  rw [map_pow,down_T,phi_monomial h i y (Part.weigh y (basis y i)) rfl]

def value (y : A m) (c : Fin m → ℤ) :=
  -(∑ j : Fin m, (∑ i : Fin m, (i.val+1 : ℤ)*entry y j i*c i) •
      SG.rotation m (j.val+1) 1)

theorem formula (a : Part y) :
    digit h (down m a.val) (down m y)=value y (coord y a) := by
  change symbols h y a = _
  rw [apply_sum (symbols h y) a,value]
  simp only [symbol_basis,phi_formula,smul_neg,Finset.sum_neg_distrib]
  congr 1
  simp only [Finset.smul_sum,Finset.sum_smul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  rw [← natCast_zsmul,← mul_smul ((↑(i.val+1:ℕ)):ℤ),← mul_smul,Nat.cast_add,Nat.cast_one, mul_comm (coord y a i)]
  rfl

end WilliamsSSE.Paper.Euler
end
