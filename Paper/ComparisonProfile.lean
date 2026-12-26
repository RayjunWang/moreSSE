import Paper.ComparisonPhase

/-! # Comparison profiles for recurrent matrices -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Comparisons
open Williams Williams.Components WilliamsSSE.Signed WilliamsSSE.Actions WilliamsSSE.SG WilliamsSSE.Growth

variable {u : ℕ} {I J : Type} [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]
  {A : Matrix I I ℕ} {B : Matrix J J ℕ}

abbrev Paints (u : ℕ) (I J : Type) := (I → J → Bool) × (I → Palette u)

theorem recurrent (lift : FiniteMixing) (b : Fintype.card I ≤ u)
    (ra : Recurrent A) (rb : Recurrent B) :
    ∃ f : Matrix I J ℕ → Paints u I J, Separates A B f := by
  let g := levels A
  have a : Filtered g g A := levels_filtered A
  have ia : Internal g A := levels_internal A
  choose f hf using one_cell lift b ra rb a ia
  refine ⟨fun U => (mask U,fun i => f i U),?_⟩
  intro U W V Z k l s q t
  have e : mask U = mask W := congrArg Prod.fst t
  have y := (q.order a).2
  have w := advancing g W
  rw [← same_names e] at y w
  apply ordered_extension (compose s q.flip) ra ra a a ((advancing g U).mul y)
    (w.mul (s.order a).2) ia ia
  intro i
  by_cases m : ∃ x, g x = i
  · obtain ⟨x,rfl⟩ := m
    exact hf x s q e (congrFun (congrArg Prod.snd t) x)
  · have no : ∀ j : Cell g i, False := fun j => m ⟨j.val,j.property⟩
    exact empty_realizes no no

def number (u : ℕ) := 2^(u*u) * ((degree u+1)^degree u)^u

theorem palette_size (u : ℕ) : Fintype.card (Palette u) ≤ (degree u+1)^degree u := by
  let f (v : Palette u) (j : Fin (degree u)) : Fin (degree u+1) :=
    ⟨(v j).val,(v j).isLt.trans_le (Nat.succ_le_succ (Nat.le_of_lt j.isLt))⟩
  have e : Function.Injective f := by
    intro x y h
    exact funext fun i => Fin.ext (congrArg (@Fin.val (degree u+1)) (congrFun h i))
  simpa only [Fintype.card_fun,Fintype.card_fin] using Fintype.card_le_of_injective f e

theorem cardinal (I : Type) [Fintype I] [DecidableEq I] :
    Fintype.card (Paints (Fintype.card I) I I) ≤ number (Fintype.card I) := by
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_bool,
    ← pow_mul,Fintype.card_fun]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (palette_size _) _)

end WilliamsSSE.Paper.Comparisons
end
