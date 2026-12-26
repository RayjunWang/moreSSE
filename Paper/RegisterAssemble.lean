import Paper.RegisterSupplies

/-! # The readable delayed representative of an adjusted seed -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Module
variable {E F : X → Type} [∀ x, Ring (E x)] [∀ x, Algebra ℚ (E x)]
  [∀ x, Ring (F x)] [∀ x, Algebra ℚ (F x)]
  {s t r : X → ℕ} {o : ∀ x, Basis (Fin (s x)) ℚ (E x)}
  {b : ∀ x, Basis (Fin (t x)) ℚ (F x)}
  {z w e f : ∀ x, E x} {Λ : ∀ x, Subring (E x)} {Ω : ∀ x, Subring (F x)}
  {π : ∀ x, E x →+* F x}
open MulOpposite
open Corner (Object Loop Pair Cleared)
open Comparison (evaluate)
variable {O : ∀ x, Object (Λ x) (z x) (e x)} {T : ∀ x, Set (Loop (O x))}
  {k B : X → ℕ} {u : ∀ x, List (Loop (O x) × ℕ)}
  {g : ∀ x, Pair (Λ x) (z x) (e x) (f x)}

theorem Supply.adjust (d : OrderData Γ Λ o) (p : Supply Γ o k T)
    (c : Coordinates Γ o e)
    (b : Short Γ B) (h : ∀ x, (u x).length ≤ B x)
    (l : ∀ x, ∀ a ∈ u x, a.1 ∈ T x ∧ a.2 < 2^B x)
    (r : ∀ x, Cleared (Λ x) (z x) (k x) (g x).forward (g x).back)
    (t : Coordinates Γ o (fun x => z x^k x*(g x).forward)) :
    ∃ j, Small Γ.size j ∧
      (∀ x, Cleared (Λ x) (z x) (j x) ((g x).adjust (evaluate (u x))).forward
        ((g x).adjust (evaluate (u x))).back) ∧
      Coordinates Γ o (fun x => z x^j x*((g x).adjust (evaluate (u x))).forward) := by
  have w : Small Γ.size (fun x => stepTotal (u x)) :=
    (b.small.mul b.bound).mono fun x =>
      (steps_le fun a m => (l x a m).2).trans (Nat.mul_le_mul_right _ (h x))
  refine ⟨_,(p.scale.mul w).add p.scale,fun x => ?_,?_⟩
  · exact (cleared_eval _ (u x) fun a m => p.clear _ _ (l x a m).1).join (r x) (O x).central
  refine (d.mul (p.product d c b h l) t).congr fun x => ?_
  change _ = _ * ((evaluate (u x)).val.forward*(g x).forward)
  rw [pow_add,mul_assoc,← mul_assoc (evaluate (u x)).val.forward,
    ← (((O x).central _).pow_left (k x)).eq,mul_assoc _ (evaluate (u x)).val.forward,mul_assoc]

end WilliamsSSE.Paper.Machine
end
