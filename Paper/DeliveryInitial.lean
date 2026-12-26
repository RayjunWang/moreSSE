import Paper.DeliveryClear

/-! # Obtaining a reference word lift from a positive input pair -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Williams Williams.PositiveDelay Williams.Components WilliamsSSE.Filtered
variable {J K R : X → Type}
  [∀ x, Fintype (J x)] [∀ x, LinearOrder (J x)]
  [∀ x, Fintype (K x)] [∀ x, DecidableEq (K x)]
  [∀ x, PartialOrder (R x)] [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)]
  {A : ∀ x, Matrix (J x) (J x) ℕ} {D : ∀ x, Matrix (K x) (K x) ℕ}
  {l : ∀ x, J x → R x} {r : ∀ x, K x → R x}
  {q k : X → ℕ}
  {U : ∀ x, Matrix (J x) (K x) ℤ} {V : ∀ x, Matrix (K x) (J x) ℤ}
open Module
open Corner (Observation Clock Mark WordLift Object Pair port combined Reads Cleared)
open StableOrder (watch)
variable {E : X → Type} [∀ x, Ring (E x)] [∀ x, Algebra ℚ (E x)]
  {Λ : ∀ x, Subring (E x)}
  {s d c η θ α β : X → ℕ}
  {o : ∀ x, Basis (Fin (s x)) ℚ (E x)}
  {z e f P : ∀ x, E x}
  {ρ : ∀ x, E x →ₐ[ℚ] Matrix (J x ⊕ K x) (J x ⊕ K x) ℚ}
  {ψ : ∀ x, E x →ₗ[ℚ] Matrix (J x ⊕ K x) (J x ⊕ K x) ℚ}
  {a : ∀ x, Linear.Frame (A x) (l x) (q x)}
  {b : ∀ x, Linear.Frame (D x) (r x) (q x)}
  {O : ∀ x, Object (Λ x) (z x) (e x)}
  {W : ∀ x, Fin (s x) → Matrix (J x ⊕ K x) (J x ⊕ K x) ℤ}
  {C : ∀ x, Matrix (J x ⊕ K x) (J x ⊕ K x) ℤ}
  {y : ∀ x, Pair (Λ x) (z x) (e x) (f x)}
open StableOrder
variable {ι : ∀ x, blocks (A x) (D x) (l x) (r x) →+* E x}

omit [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] in
theorem initial_word
    (proj : ∀ x, Projection (ι x (port (a x) (b x))) (P x) (c x+1))
    (compat : ∀ x Z, ρ x (ι x Z)=up Z.val)
    (h : ∀ x, Linear.Pair (A x) (D x) (l x) (r x) (q x) (U x) (V x) (k x))
    (p : ∀ x, Good (U x)) (t : ∀ x, Good (V x))
    (g : ∀ x, Linear.Lifts (A x) (D x) (U x)) (x : X) :
    ∃ y : Pair (adjoin (ι x).range (proj x)) (clock (ι x (port (a x) (b x))) (P x))
      (P x*ι x (Filtered.fst (A x) (D x) (l x) (r x)))
      (P x*ι x (Filtered.snd (A x) (D x) (l x) (r x))),
      WordLift (a x) (b x) (watch (ρ x) (P x)) y.forward := by
  obtain ⟨Y,Z,k₁,p₁,q₁,m⟩ := witness (a x) (b x) (h x) (p x) (t x)
  obtain ⟨y,_,_,s⟩ := (proj x).positive (compat x) (PhaseColor.clock_q (a x) (b x))
    k₁ (tick_pos (a x) (b x)) p₁ q₁
  exact ⟨y,lift_source s m (g x)⟩

theorem Stored.height {I L : X → Type} {T : ∀ x, Matrix (I x) (L x) ℤ}
    (p : Short Γ η) (h : ∀ x, Linear.Height (T x) (2^η x)) : Stored Γ T := by
  refine .small p.bound fun x i j => ?_
  have b := h x i j
  rw [← Int.natCast_natAbs] at b
  exact_mod_cast b

end WilliamsSSE.Paper.Machine
end
