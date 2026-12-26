import Paper.PartnerClasses
import Paper.PartnerFrame
import Paper.Coordinates

/-! # Uniform finite upper bound, including the empty matrix -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Partners
open Williams Williams.Components Signed Actions SG Growth Colours

variable {A : Square}

def profile (x : Classes A) : Fin (trim A).graph.1 → Palette A.1 :=
  label A.1 (trim A).live (trim x.out.val).graph.2 (assign (core_pair x.out.property)).U

theorem profile_injective (A : Square) : Function.Injective (profile (A:=A)) := by
  intro x y e
  have b : Fintype.card (Fin (trim A).graph.1) ≤ A.1 :=
    (Fintype.card_fin _).le.trans (trim A).small
  have r := separate b (trim A).live (trim x.out.val).live (trim y.out.val).live
    (assign (core_pair x.out.property)).lag (assign (core_pair y.out.property)).lag e
  exact out_eq (sse_cores (x:=x.out) (y:=y.out) (realizes_sse r))

instance finite_classes (A : Square) : Finite (Classes A) :=
  Finite.of_injective _ (profile_injective A)

def upper (m : ℕ) : ℕ := (degree m).factorial ^ m

/-- The finiteness assertion of Theorem 15.1, with an explicit bound
in terms of the input dimension alone. -/
theorem finite_bound (A : Square) :
    Finite (Classes A) ∧ Nat.card (Classes A) ≤ upper A.1 := by
  have q := Nat.card_le_card_of_injective _ (profile_injective A)
  rw [Nat.card_fun,Nat.card_fin,Palette,Layers.vectors_card] at q
  exact ⟨inferInstance,q.trans (Nat.pow_le_pow_right (Nat.factorial_pos _) (trim A).small)⟩

end WilliamsSSE.Paper.Partners
end
