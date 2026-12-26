import Paper.StableInversePolynomial
import Paper.StableScalar

/-! # Both inverse identities and the polynomials for the common period -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.StableOrder
open Module WilliamsSSE.Order WilliamsSSE.Filtered Williams.PositiveDelay
variable {J Z : Type} [Fintype J] [DecidableEq J] [PartialOrder Z]
  {A : Matrix J J ℤ} {l : J → Z} {n m q k : ℕ}

variable {P : algebra A l} {h : Allowed l l (A^q)} {d : ℕ}

theorem Projection.power_formulas (p : Projection (period h) P (length J)) (u : 0<q)
    {Y : Matrix J J ℤ} (w : A^exponent J*Y*A^exponent J=d • (A^exponent J)) :
    ∃ (H : Matrix J J ℤ) (a b : Polynomial ℚ),
      H=A^length J*Y*A^length J ∧ up A*up H=d • P.val ∧ up H*up A=d • P.val ∧
      Polynomial.aeval (period h) a=P ∧
      (Polynomial.aeval (period h) b).val=up (H^q) := by
  obtain ⟨H,v,b,t⟩ := p.step_inverse u w
  have a := (dim A l).trans (Nat.le_succ _)
  obtain ⟨f,hf⟩ := p.polynomial a
  have r := (p.matrix u).inverse_right v b
  cases q with
  | zero => omega
  | succ k =>
    have z : (period h).val*up (H^(k+1))=d^(k+1) • P.val := by
      rw [period_val,map_pow];exact step_power v b k
    have j : P.val*up (H^(k+1))=up (H^(k+1)) := by rw [map_pow,pow_succ',← mul_assoc,b]
    obtain ⟨g,hg⟩ := p.polynomial_inverse a (marks A l).toRingHom j z
    exact ⟨H,f,g,t,v,r,hf,hg⟩

end WilliamsSSE.Paper.StableOrder
end
