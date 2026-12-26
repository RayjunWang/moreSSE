import Paper.CoefficientArrow

/-! # Coefficient reduction takes each generator to the same symbol -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Coefficients
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open Layers Residues Polynomial
open scoped Fin.CommRing Fin.NatCast
variable {N q : ℕ} {h : 0 < N} {f g : Polynomial ℤ}

theorem axis_rotation (i : Fin N) :
    axis N i = SG.rotation N (i.val+1) 1 := by
  funext j
  by_cases e : i = j
  · subst j
    rw [axis_here]
    simp only [SG.rotation,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
    rfl
  have b : i.val ≠ j.val := fun u => e (Fin.ext u)
  simp [axis,Pi.single_eq_of_ne (Ne.symm e),SG.rotation,b]

def hbar (h : 0 < N) (q : ℕ) (i : Fin N) := arrow h q (standard h (axis N i))

theorem reduce_parameter (N q : ℕ) :
    redSeries N q (tau N) = parameter N q := evalMod_apply (parameter_pow N q) (series_zero N q)

theorem reduce_geo (N q : ℕ) (u : RingAt N) (n : ℕ) :
    redSeries N q (geometric u n) = geometric (redSeries N q u) n := by
  induction n with
  | zero => exact map_zero _
  | succ n ih => rw [geometric,map_add,map_one,map_mul,ih,geometric]

theorem hbar_symbol (h : 0 < N) (q : ℕ) (i : Fin N) (e : 0 < i.val) :
    (hbar h q i).toMul.val = Symbols.ds (parameter N q ^ i.val) (parameter N q)
      (geometric (parameter N q * parameter N q ^ i.val) N) := by
  rw [hbar,arrow_word,axis_rotation,standard_symbols,Forward.basis h i.val e,
    Factorial.mapped,reduce_geo,map_mul,map_pow,reduce_parameter]

end WilliamsSSE.Paper.Coefficients
end
