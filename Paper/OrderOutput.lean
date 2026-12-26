import Paper.OrderGenerators
import Paper.OrderCodes

/-! # Computing rational coordinates of generators from the matrix list -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.OrderLocalization
open WilliamsSSE.Order Corner Module Matrix
variable {E : Type} [Ring E] [Algebra ℚ E] {Λ : Subring E} {z e f : E}
  {s d r n : ℕ} {o : Basis (Fin s) ℚ E}
  {b : Basis (Fin n) ℚ (part e)} {c : Basis (Fin n) ℚ (part f)}

variable (a : Central Λ z) {c₁ : Basis (Fin n) ℚ (part (1:E))}

/-- A vector of coefficients for a right multiplier. -/
def coordinates (b : Basis (Fin n) ℚ (part (1:E))) (v : (ringAt a)ˣ) : Fin n → ℚ :=
  b.repr ⟨v.val.val, mul_one _⟩

theorem recover (b : Basis (Fin n) ℚ (part (1:E))) (g : Loop (whole a)) :
    projection (whole a) b g *ᵥ b.repr (base (one_mul 1)) = coordinates a b (readUnit a g) := by
  change LinearMap.toMatrix b b (act g.val.src) *ᵥ _ = _
  rw [LinearMap.toMatrix_mulVec_repr]
  have e : act g.val.src (base (one_mul 1)) =
      (⟨(readUnit a g).val.val, mul_one _⟩ : part (1:E)) :=
    Subtype.ext (one_mul _)
  rw [e]
  rfl

omit [Algebra ℚ E] in
theorem multipliers {T : List (Loop (whole a))} (h : Generates T) :
    Generates (T.map (readUnit a)) := by
  let S := Submonoid.closure {v | v ∈ T.map (readUnit a)}
  have m (g : Loop (whole a)) : readUnit a g ∈ S := by
    induction h g using Submonoid.closure_induction with
    | mem x hx => exact Submonoid.subset_closure (List.mem_map_of_mem hx)
    | one => exact S.one_mem
    | mul x y _ _ hx hy => rw [read_mul]; exact S.mul_mem hy hx
  intro v
  have t := m (writeUnit a v)
  rw [read_write] at t
  exact t

theorem code_spec (p : Input Λ z o d r) (u : Data Λ o 1 c₁) :
    ∃ T : List (ringAt a)ˣ, Generates T ∧
      T.map (coordinates a c₁) =
        values (Local.coeff o z) d r (model o c₁) (c₁.repr (base (one_mul 1))) := by
  obtain ⟨t,h,g⟩ := loops p u (whole a)
  refine ⟨_,multipliers a g,?_⟩
  rw [values,← h,List.map_map,List.map_map]
  exact congrArg (fun F => t.map F) (funext fun x => (recover a c₁ x).symm)

end WilliamsSSE.Paper.OrderLocalization
end
