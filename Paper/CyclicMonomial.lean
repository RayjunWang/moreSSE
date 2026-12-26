import Paper.SymbolProduct
import Paper.CyclicExpansion

/-! # The monomial identity at an arbitrary truncation in Section 3 -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Cycles
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
variable {N a : ℕ}

/-- The second exponent b is written k+1. The right hand side includes
the zero value for a + b greater than the truncation level. -/
theorem high_symbol (h : 0 < N) (p : 0 < a) (k : ℕ) {v : RingAt N}
    (u : (1 - tau N ^ a * tau N ^ (k+1)) * v = 1) :
    Symbols.ds (tau N ^ a) (tau N ^ (k+1)) v =
      (Layers.encode h ((k+1) • generator N (a+k+1))).val := by
  have g : Residues.Permitted h (tau N ^ a) (tau N ^ (k+1)) := by
    simp [Residues.Permitted, aug_zero]
  rw [← Residues.read g u, Residues.monomials h p k, generator, smul_neg]

end WilliamsSSE.Paper.Cycles
end
