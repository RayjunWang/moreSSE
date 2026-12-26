import Paper.DeliveryProject

/-! # A polynomial-width certificate for a signed pair with a positive word lift -/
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

theorem deliver (i : Few Γ J) (j : Few Γ K) (sq : Small Γ.size q)
    (v : Short Γ η)
    (a : ∀ x, Linear.Frame (A x) (l x) (q x)) (b : ∀ x, Linear.Frame (D x) (r x) (q x))
    (ha : ∀ x i j, A x i j ≤ 2^η x) (hb : ∀ x i j, D x i j ≤ 2^η x)
    (t : ∀ x, 0<q x) (ra : ∀ x, Components.Recurrent (A x))
    (h : ∀ x, Linear.Pair (A x) (D x) (l x) (r x) (q x) (U x) (V x) (k x))
    (ga : ∀ x, Good (U x)) (gb : ∀ x, Good (V x))
    (g : ∀ x, Linear.Lifts (A x) (D x) (U x)) : BothWays Γ A D l r q := by
  let B := fun x => diagPair (A x) (D x)
  let L := fun x => Sum.elim (l x) (r x)
  let s := fun x => finrank ℚ (algebra (B x) (L x))
  have m := Few.sum i j
  have e : Short Γ s := (m.mul m).mono fun x => StableOrder.dim (B x) (L x)
  have y (x) : Linear.Height (B x) (2^η x) :=
    block_bound (scaled_input (ha x)) (scaled_input (hb x))
  choose P p using fun x => choose_projection (block_time (a x) (b x))
  choose d dp dt w u using fun x => (p x).bounds (t x) (y x)
  choose C vc hc using w
  choose o sz W eW hW using fun x => matrix_basis (p x) (dp x) (dt x)
    (vc x) (hc x) (y x) (m:=s x) rfl
  let ρ := fun x => marks (B x) (L x)
  have obs (x) := (sz x).observe (Corner.combined_int (A x) (D x)) (y x)
  have W₀ : Stored Γ (fun x => stacked (W x)) := by
    exact Stored.height (basisBits_short m e v) (fun x ij a => hW x a ij.1 ij.2)
  have modl : Model Γ o (fun x => (ρ x).toLinearMap) d W :=
    ⟨m,(minorBits_short m v).bound.mono dt,dp,fun x => fun _ _ a => Subtype.ext a,W₀,eW⟩
  have sc : Stored Γ C := Stored.height (projectionBits_short m v) hc
  have st : Stored Γ (fun x => (port (a x) (b x)).val) :=
    (Stored.height v y).pow sq m
  exact projected (a:=a) (b:=b) (ι:=fun x => embed (B x) (L x)) (ρ:=ρ) i j sq
    (m.mul m).small (Stored.height v (fun x => scaled_input (ha x)))
    (Stored.height v (fun x => scaled_input (hb x))) st modl e (tableBits_short m e v)
    (idBits_short m e v) (fun x => (sz x).table) sc
    (fun x => by rw [Nat.cast_smul_eq_nsmul];exact vc x) p (fun _ => record) u
    (fun x => (sz x).endpoints) obs t ra h ga gb g

end WilliamsSSE.Paper.Machine
end
