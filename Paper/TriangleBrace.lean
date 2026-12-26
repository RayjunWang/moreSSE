import Paper.TriangleUnit

/-! # The product law on a single pair of indices -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.TriangleSymbol
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open WilliamsSSE.Paper.Symbols (ds)
variable {R : Type} [CommRing R] {i j k l : ℕ} {a b c f r s t x y : R}
variable {u v w : Rˣ}

theorem skew (u v : Rˣ) : brace u v=(brace v u)⁻¹ := by
  rw [← common_first n01 n02 n12,bracket_swap,common_first n02 n01 n12.symm]

theorem central (u v : Rˣ) (z : St R) : Commute (brace u v) z :=
  Symbols.central (by rw [to_factor,vr]) _

theorem braid (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (u v : Rˣ) :
    tor i j u * tor i k v = brace u v * (tor i k v * tor i j u) := by
  rw [← common_first ij ik jk,← bracket_mul]

theorem tor_one (_ij : i ≠ j) : tor i j (1:Rˣ)=1 := by
  change swap i j (1:R) 1 * swap i j (-1) (-1)=1
  rw [swap_neg,mul_inv_cancel]

theorem tor_ratio (_ij : i ≠ j) (u v : Rˣ) :
    tor i j u * (tor i j v)⁻¹ =
      swap i j (u:R) (↑u⁻¹) * swap i j (-(v:R)) (-↑v⁻¹) := by
  rw [tor,tor,H,H,swap_neg i j (v:R),mul_inv_rev,← mul_assoc,
    mul_inv_cancel_right]

theorem action (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (u v : Rˣ) :
    tor i k u * tor i j v =
      tor i j (u*v)*(tor i j u)⁻¹ * tor i k u := by
  rw [tor_ratio ij]
  change tor i k u * H i j (v:R) (↑v⁻¹) = _
  rw [H,← assoc,shift_swap u ij ik jk,assoc,
    shift_swap u ij ik jk,← assoc]
  simp [mul_inv_rev]

theorem multiply (ij : i ≠ j) (u v : Rˣ) :
    tor i j u * tor i j v = brace u v * tor i j (u*v) := by
  let k := i+j+1
  have ik : i ≠ k := by unfold k;omega
  have jk : j ≠ k := by unfold k;omega
  have w := (braid ik ij jk.symm v u).symm.trans (action ij ik jk v u)
  rw [← assoc,mul_right_cancel_iff,eq_mul_inv_iff_mul_eq,assoc,mul_comm v u,skew v u,
    inv_mul_eq_iff_eq_mul] at w
  exact w

theorem brace_one (u : Rˣ) : brace u 1 = 1 := by
  have w := multiply n01 u 1
  rw [tor_one n01,mul_one,mul_one] at w
  exact (mul_right_cancel (w.symm.trans (one_mul _).symm))

theorem one_brace (v : Rˣ) : brace 1 v = 1 := by rw [skew,brace_one,inv_one]

end WilliamsSSE.Paper.TriangleSymbol
end
