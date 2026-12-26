import Paper.BilateralCodes

/-!
# A one-block code has a letter map on the symbols that occur
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy
open scoped Classical
variable {G H K : Graph} {m n a b : ℕ}

theorem zero_window {x y : G.X} (h : x.val 0 = y.val 0) : Window 0 0 x y := by
  intro i p q
  rwa [show i = 0 by omega]

theorem Code.Reads.ask {C : Code G H} (h : C.Reads 0 0) :
    ∃ f : G.V → Option H.V, ∀ (x : G.X) (i : ℤ),
      f (x.val i) = some ((C.e x).val i) := by
  let f (a : G.V) := if d : ∃ x : G.X, x.val 0 = a then
      some ((C.e d.choose).val 0) else none
  have hf (x : G.X) : f (x.val 0) = some ((C.e x).val 0) := by
    have d : ∃ y : G.X, y.val 0 = x.val 0 := ⟨x,rfl⟩
    unfold f
    rw [dif_pos d, h _ x (zero_window d.choose_spec)]
  refine ⟨f, fun x i => ?_⟩
  have z := hf (shift x i)
  rwa [C.time,shift_at,shift_at] at z

end WilliamsSSE.Paper.Conjugacy
end
