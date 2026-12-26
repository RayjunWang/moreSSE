import Paper.NormalTail

/-! # A common polynomial denominator for the regular part -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Normalization
open Williams Williams.Rounding Williams.Crossing Williams.Rounding.Hub
open Estimate Duration PowerSeries
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {s : Scale} {r R f : ℝ} {w : Rounding.S}
  {n d m k l j p c N B T D : ℕ}
  {Z T₀ U : Scalar} {x : Sheet I}
  {H : Matrix I I Rounding.S} {a b : I → ℝ}


omit [Fintype I] in
theorem clear_board {B : Bridge.Board I} {V : I → Rounding.S}
    (z : Duration.Valid Z) (vg : Rounding.Hub.Valid (B.graph (center Z)))
    (ip : ∀ i, IP (V i)) (s : schur w B.D B.entrance B.exit = Rounding.start V - H)
    (inv : (1-lift Z () ())*w=1) (i j : I) : IP ((1-lift Z () ())*H i j) := by
  have t := congrArg (fun Y => Y i j) s
  simp only [schur,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.vecMulVec_apply] at t
  have eq : H i j = w * (B.entrance i*B.exit j) -
      (B.D i j - Rounding.start V i j) := by
    linear_combination t
  rw [eq,mul_sub,← mul_assoc _ w,inv,one_mul]
  exact ((at_entrance vg i).mul (at_exit vg j)).sub
    ((IP.one.sub (z.2.ip _ _)).mul ((at_marks vg i j).sub (start_ip ip i j)))

omit [Fintype I] in
/-- Multiplication by the central denominator clears the high part before
subtracting its leading term. -/
theorem clear_high (h : Fit k d p c T₀ U x)
    (z : Duration.Valid Z) (g : Standard l k x.D)
    (inv : (1-lift Z () ())*w=1) (i j : I) :
    IP ((1-lift Z () ())*highPart k x Z i j) := by
  exact clear_board (B := x.board) z (h.graph z) (basic_ip _ _)
    (split_schur h g z inv) inv i j

omit [Fintype I] [DecidableEq I] in
theorem rational (k : ℕ) (r : ℝ) (z : Duration.Valid Z)
    (e : ∀ i j, IP ((1-lift Z () ())*H i j)) (a b : I → ℝ) :
    ∃ q : Polynomial ℝ, constantCoeff (q : Rounding.S) = 1 ∧
      ∀ i j, ∃ p : Polynomial ℝ,
        (q : Rounding.S) * (H - poleTerm r k a b) i j = (p : Rounding.S) := by
  obtain ⟨v,hv⟩ := poly_rep (IP.one.sub (z.2.ip () ()))
  let q := v * (1 - Polynomial.C r⁻¹ * Polynomial.X)
  have qc : (q : Rounding.S) = (1-lift Z () ())*divisor r := by
    simp only [q,Polynomial.coe_mul,Polynomial.coe_sub,Polynomial.coe_one,
      Polynomial.coe_C,Polynomial.coe_X,hv,divisor]
  refine ⟨q,?_,?_⟩
  · rw [qc]
    simp [divisor,Deep.const (by decide) (z.1.deep () ())]
  intro i j
  obtain ⟨p,hp⟩ := poly_rep (e i j)
  refine ⟨(1 - Polynomial.C r⁻¹ * Polynomial.X)*p -
    v * Polynomial.C (a i * b j) * (Polynomial.C ((r^k)⁻¹) * Polynomial.X^k),?_⟩
  rw [qc]
  simp only [Matrix.sub_apply,poleTerm,Matrix.of_apply,Polynomial.coe_sub,Polynomial.coe_mul,
    Polynomial.coe_one,Polynomial.coe_pow,Polynomial.coe_C,Polynomial.coe_X,hp,hv]
  rw [← clear_tail]
  unfold divisor
  ring

end WilliamsSSE.Paper.Normalization
end
