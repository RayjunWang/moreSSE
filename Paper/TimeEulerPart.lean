import Paper.TimeTotal
import Paper.TransportEvaluation

/-! # Recovering Euler coordinates after modular clearing -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
open Williams.Restriction.Truncation Williams.Layer Residues Matrix Finset
open Euler
variable {N M k l : ℕ} {y : A N} {a₀ b₀ : Part y}

theorem part_sub (a b : Part y) :
    (a-b).val = inv b.val y * (a.val-b.val) := by
  have q : a.val-b.val = (a-b).val * (1-b.val*y) := by
    have u := congrArg Part.val (show b + (a-b) = a by abel)
    rw [Part.val_add,Symbols.plus,mul_comm y] at u
    exact sub_eq_iff_eq_add'.mpr u.symm
  rw [q,mul_left_comm, mul_comm (inv _ _),b.ok.unit,mul_one]

theorem part_copies (a : Part y) (m : ℕ) :
    (m • a).val = copies a.val y m := by
  induction m with
  | zero => simp [copies]
  | succ m ih => rw [succ_nsmul,Part.val_add,ih,copies.eq_2]

theorem coord_basis_nat (y : A N) (j i : Fin N) (m : ℕ) :
    coord y (m • Euler.basis y j) i = if i=j then (m : ℤ) else 0 := by
  have e : generate y (Pi.single j (m : ℤ)) = m • Euler.basis y j := by
    rw [Euler.single,natCast_zsmul]
  rw [← e]
  have t : coord y (generate y (Pi.single j (m : ℤ))) = Pi.single j (m : ℤ) :=
    (AddEquiv.ofBijective _ (bijective y)).symm_apply_apply _
  rw [t,Pi.single_apply]

end WilliamsSSE.Paper.Fast
end
