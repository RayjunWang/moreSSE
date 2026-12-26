import Paper.DeliveryContinuation

/-! # Readable forward and reverse maps preserving a word lift -/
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

omit [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)] in
theorem Ready.complete
    (i : Few Γ J) (j : Few Γ K) (sq : Small Γ.size q) (sc : Small Γ.size c)
    (sa : Stored Γ fun x => ints (A x)) (sd : Stored Γ fun x => ints (D x))
    (st : Stored Γ fun x => (port (a x) (b x)).val)
    (m : Model Γ o (fun x => (ρ x).toLinearMap) d W)
    (d₀ : OrderData Γ Λ o) (p : Stored Γ C)
    (v : ∀ x, up (C x)=(d x:ℚ) • ρ x (P x))
    (obs : ∀ x, Observation (Λ x) (o x) (combined (A x) (D x)) (watch (ρ x) (P x)) (η x) (θ x))
    (w : ∀ x, Clock (Λ x) (z x) (combined (A x) (D x)) (watch (ρ x) (P x))
      (port (a x) (b x)) (q x) (c x))
    (f₁ : ∀ x, Mark (watch (ρ x) (P x)) (port (a x) (b x)) (c x) (e x)
      (Filtered.fst (A x) (D x) (l x) (r x)))
    (f₂ : ∀ x, Mark (watch (ρ x) (P x)) (port (a x) (b x)) (c x) (f x)
      (Filtered.snd (A x) (D x) (l x) (r x)))
    (h : Ready Γ o y) (g : ∀ x, WordLift (a x) (b x) (watch (ρ x) (P x)) (y x).forward) :
    BothWays Γ A D l r q := by
  obtain ⟨k,b₀,r₀,c₀⟩ := h
  choose U V y₀ _ t using fun x =>
    Corner.integral_pair (obs x) (w x) (f₁ x) (f₂ x) (p:=y x) (r₀ x) le_rfl
  have r := m.read d₀ p v st sc w c₀ y₀
  have s := sc.add b₀
  exact bothWays i j sq (s.add s) sa sd
    (r.submatrix (fun _ => Sum.inl) (fun _ => Sum.inr))
    (fun x => pair_out (a x) (b x) (t x)) (fun x => (g x).all (y₀ x))

end WilliamsSSE.Paper.Machine
end
