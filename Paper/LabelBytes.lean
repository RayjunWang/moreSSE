import Paper.LabelInput

/-! # Relating the level to both bounds on the input bit length -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast.Materialize
open Williams WilliamsSSE.Bridge Polynomial
open WilliamsSSE.Paper.Factorial
variable {U V : Type} {Γ : View U} {Δ : View V}
variable {n d b a i : U → ℕ} {F G : U → Z}
open Williams.Layer Symbols
open scoped Fin.CommRing
variable {N : ℕ} {v : ∀ x, SG.Vector (n x)}
open Machine.Binary
open ShortLag (digits)

theorem width_bounds (z : Request) :
    z.1-1 ≤ ∑ i, ShortLag.digits (residues z i) ∧
    (∑ i, ShortLag.digits (residues z i)) ≤ z.1*z.1 := by
  constructor
  · have h := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
      (show 1 ≤ ShortLag.digits (residues z i) by unfold ShortLag.digits;omega)
    simpa using h
  have h := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    (show ShortLag.digits (residues z i) ≤ z.1 from
      (Nat.succ_le_succ (Nat.log_le_self 2 _)).trans
        (show residues z i < z.1 by have := letters z i;omega))
  simpa using h.trans (show (∑ _ : Fin (z.1-1), z.1) ≤ z.1*z.1 by
    simpa using Nat.mul_le_mul_right z.1 (Nat.sub_le z.1 1))

theorem bit_bounds (z : Request) :
    z.1 ≤ (input z).size ∧ input z < 2^(3*(z.1+1)+3*(z.1*z.1)+1) := by
  have a := encode_bounds (residues z) 1
  have b := push_bounds z.1 (encode (residues z) 1)
  obtain ⟨l,h⟩ := width_bounds z
  have u : ShortLag.digits z.1 ≤ z.1+1 := Nat.succ_le_succ (Nat.log_le_self 2 z.1)
  have u0 : 0 < ShortLag.digits z.1 := Nat.succ_pos _
  constructor
  · have w := (Nat.mul_le_mul_left _ a.1).trans b.1
    rw [mul_one,← pow_add] at w
    have e := Nat.lt_size.mpr w
    unfold input
    omega
  apply b.2.trans_le
  apply (Nat.mul_le_mul_left _ a.2).trans
  rw [← mul_assoc,← pow_add,pow_succ]
  apply Nat.mul_le_mul_right 2
  apply Nat.pow_le_pow_right (by decide)
  omega

def view : View Request where
  size := Sigma.fst
  tag := input
  bound := by
    have c : Tiny (fun z : Request => z.1) (fun z => z.1) := Tiny.index
    exact ((((Tiny.const 3).mul (c.add (.const 1))).add
      ((Tiny.const 3).mul (c.mul c))).add (.const 1)).bound.mono fun z => (bit_bounds z).2.le

end WilliamsSSE.Paper.Fast.Materialize
end
