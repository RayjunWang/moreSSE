import Paper.DeliveryInitial

/-! # Reading both maps for a projected order -/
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

theorem projected (i : Few Γ J) (j : Few Γ K)
    (sq : Small Γ.size q) (sc : Small Γ.size c)
    (sa : Stored Γ fun x => ints (A x)) (sd : Stored Γ fun x => ints (D x))
    (st : Stored Γ fun x => (port (a x) (b x)).val)
    (m : Model Γ o (fun x => (ρ x).toLinearMap) d W)
    (ss : Short Γ s) (ta : Short Γ α) (tb : Short Γ β)
    (hm : ∀ x, Forms.ProductBound (o x) (2^α x))
    (p : Stored Γ C) (v : ∀ x, up (C x)=(d x:ℚ) • ρ x (P x))
    (proj : ∀ x, Projection (ι x (port (a x) (b x))) (P x) (c x+1))
    (compat : ∀ x Z, ρ x (ι x Z)=up Z.val)
    (u : ∀ x, ∃ w ∈ adjoin (ι x).range (proj x),
      clock (ι x (port (a x) (b x))) (P x)*w = d x^q x • (1:E x))
    (en : ∀ x (Y : blocks (A x) (D x) (l x) (r x)), Linear.Height Y.val 1 → Corner.limited (o x) (2^β x) (P x*ι x Y))
    (obs : ∀ x, Observation (adjoin (ι x).range (proj x)) (o x) (combined (A x) (D x))
      (watch (ρ x) (P x)) (η x) (θ x))
    (t : ∀ x, 0<q x) (ra : ∀ x, Components.Recurrent (A x))
    (h : ∀ x, Linear.Pair (A x) (D x) (l x) (r x) (q x) (U x) (V x) (k x))
    (ga : ∀ x, Good (U x)) (gb : ∀ x, Good (V x))
    (g : ∀ x, Linear.Lifts (A x) (D x) (U x)) : BothWays Γ A D l r q := by
  let Λ := fun x => adjoin (ι x).range (proj x)
  have n : OrderData Γ Λ o := ⟨ss,fun x => (obs x).integral,_,ta.bound,hm⟩
  have z₀ (x) := clock_mem (proj x) (Λ:=(ι x).range) ⟨_,rfl⟩
  have c₀ := m.clock n z₀ st (C:=C) p (fun x => (compat x _).symm) v
  have a₁ (x) := left_end (A x) (D x) (l x) (r x)
  have b₁ (x) := right_end (A x) (D x) (l x) (r x)
  have O (x) := (proj x).object (Λ:=(ι x).range)
    (x:=ι x (Filtered.fst (A x) (D x) (l x) (r x))) ⟨_,rfl⟩ (by rw [← map_mul,(a₁ x).1])
  have G (x) := (proj x).object (Λ:=(ι x).range)
    (x:=ι x (Filtered.snd (A x) (D x) (l x) (r x))) ⟨_,rfl⟩ (by rw [← map_mul,(b₁ x).1])
  have clk (x) := (proj x).timing (compat x) (PhaseColor.clock_q (a x) (b x))
  have fst (x) := (proj x).mark (compat x) (a₁ x).1 (tick_center (a x) (b x) _)
  have snd (x) := (proj x).mark (compat x) (b₁ x).1 (tick_center (a x) (b x) _)
  choose y good using initial_word proj compat h ga gb g
  have el (x) := en x _ (a₁ x).2
  have ready := reduced_stock n c₀ hm ta tb el (fun x => en x _ (b₁ x).2)
    O G (fun x => (proj x).unit) z₀ m.pos m.scale u y
  obtain ⟨r₁,t₁,w₁⟩ := ready.prepare n i
    (n.limited tb.bound (fun x => (O x).mem) el) ra t obs clk fst z₀ (y:=y) good
  exact t₁.complete i j sq (sc.add (.const 1)) sa sd st m n p v obs clk fst snd w₁

end WilliamsSSE.Paper.Machine
end
