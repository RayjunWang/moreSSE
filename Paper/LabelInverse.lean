import Paper.LabelFold

/-! # The truncated inverse and the remaining shear parameters -/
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

theorem label_r (h : Brief Γ d) (b : Brief Γ n) (t : Colors Γ v) :
    Through Γ d (fun y => invF (v y)) := by
  apply Through.cut _ b.can
  refine ((label_x h b t).mul Through.time h).geometric_series h (b.add (.lit 1))
    (((Tiny.const 2).mul (b.short.mul b.short)).add (.const 0)) ?_
  exact fun y => (x_small _).mul Factorial.Small.variableX

theorem label_f (h : Brief Γ d) (b : Brief Γ n) (t : Colors Γ v) :
    Through Γ d (fun y => Factorial.f (v y)) :=
  Through.one.sub ((label_x h b t).mul Through.time h)

theorem label_p (h : Brief Γ d) (b : Brief Γ n) (t : Colors Γ v) :
    Through Γ d (fun y => Factorial.p (v y)) :=
  ((label_x h b t).mul (label_r h b t) h).cut b.can

theorem label_q (h : Brief Γ d) (b : Brief Γ n) (t : Colors Γ v) :
    Through Γ d (fun y => Factorial.q (v y)) :=
  (Through.time.mul (label_r h b t) h).cut b.can

end WilliamsSSE.Paper.Fast.Materialize
end
