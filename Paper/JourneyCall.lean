import Paper.JourneyChecks

/-! # Picking a successful candidate from a finite numbered family -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Williams Williams.PositiveDelay
namespace Journey
variable {m d r k l u v b c h : X → ℕ}
  {A : ∀ x, Matrix (Fin (m x)) (Fin (m x)) ℕ}
  {i j : ∀ x, Point (m x) (b x)}

theorem select_witness {I : X → Type} (D : ∀ x, Numbers (I x))
    {S : ∀ x, I x → Prop} (a : Can Γ fun x => (D x).size)
    (z : ∀ x, ∃ i, S x i)
    (t : ∀ {Y : Type} {Δ : View Y} (w : Query Δ Γ) {i : ∀ y, I (w y)},
      Named Δ (fun y => D (w y)) i → Test Δ (fun y => S (w y) (i y))) :
    ∃ i, Named Γ D i ∧ ∀ x, S x (i x) := by
  let e := fun x => (D x).key.symm ⟨0,lt_of_le_of_lt (Nat.zero_le _) ((D x).key (z x).choose).isLt⟩
  have p : Named Γ D e := (Can.lit 0).congr fun x => by simp [e]
  exact ⟨_,Named.select (S:=S) a p t,fun x => ((D x).select_spec _ (z x)).1⟩

theorem transposed {U : ∀ x, Matrix (Fin (m x)) (Fin (n x)) ℤ} (p : Entries Γ U) :
    Entries Γ (fun x => (U x)ᵀ) := fun _ _ w _ _ e f => p w f e

theorem pad_reads (e : ∀ x, r x ≤ m x) (d : Can Γ r)
    {H : ∀ x, Board (r x)} (h : Entries Γ H) :
    Entries Γ (fun x => pad (e x) (e x) (H x)) :=
  ((embed_reads e).mul h d).mul (transposed (embed_reads e)) d

end Journey

end WilliamsSSE.Paper.Machine
end
