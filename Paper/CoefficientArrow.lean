import Paper.CoefficientSymbolTest
import Paper.ForwardDelta

/-! # The map on the relative groups in the paper's symbol basis -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Coefficients
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open Layers Residues Polynomial
open scoped Fin.CommRing Fin.NatCast
variable {N q : ℕ} {h : 0 < N} {f g : Polynomial ℤ}

def standard (h : 0 < N) : SG.Vector N ≃+ Obstruction.Kernel h :=
  (AddEquiv.neg _).trans (Obstruction.read h)

theorem standard_symbols (h : 0 < N) (v : SG.Vector N) :
    standard h v = Forward.symbols h v := rfl

/-- Reduction of coefficients on the actual relative Steinberg kernels. -/
def arrow (h : 0 < N) (q : ℕ) : Obstruction.Kernel h →+ Additive (relativeSeries h q) :=
  (reduction h q).comp (standard h).symm.toAddMonoidHom

theorem arrow_apply (h : 0 < N) (q : ℕ) (v : SG.Vector N) :
    arrow h q (standard h v) = reduction h q v := by
  simp only [arrow,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,
    AddEquiv.symm_apply_apply]

theorem arrow_word (h : 0 < N) (q : ℕ) (z : Obstruction.Kernel h) :
    (arrow h q z).toMul.val = push (redSeries N q) z.toMul.val := by
  obtain ⟨v,rfl⟩ := (standard h).surjective z
  rw [arrow_apply]
  exact action h q v

theorem arrow_formula (h : 0 < N) (a : 0 < q) (v : SG.Vector N) :
    coordinateIso h a (arrow h q (standard h v)) = pi N q v := by
  rw [arrow_apply,quotient]

theorem arrow_iff (h : 0 < N) (a : 0 < q) :
    Function.Bijective (arrow h q) ↔ common N ∣ q := by
  rw [← bijective h a]
  exact (Function.Bijective.of_comp_iff (reduction h q) (standard h).symm.bijective)

end WilliamsSSE.Paper.Coefficients
end
