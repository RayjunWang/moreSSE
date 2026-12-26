import Paper.DeliveryBudget

/-! # A finite-image generating family for arbitrary small order data -/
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
open Corner (Pair Object Reduction Cleared)
open WilliamsSSE.Order (part)
variable {j k N M h H : X → ℕ}
  {L : ∀ x, Fin (t x) → E x}
  {c : ∀ x, Basis (Fin (n x)) ℚ (part (π x (e x)))}
  {l : ∀ x, Basis (Fin (n x)) ℚ (part (π x (f x)))}
  {g : ∀ x, Pair (Λ x) (z x) (e x) (f x)}
open Corner (Loop)
variable {O : ∀ x, Object (Λ x) (z x) (e x)}
  {I : ∀ x, Ideal (E x)} {d B C r' m : X → ℕ}
open Corner (cap room limited)
variable {α β γ α' β' γ' : X → ℕ}

def Stock (Γ : View X) {E : X → Type} [∀ x, Ring (E x)] [∀ x, Algebra ℚ (E x)]
    {s : X → ℕ} {Λ : ∀ x, Subring (E x)} {z e : ∀ x, E x}
    (O : ∀ x, Object (Λ x) (z x) (e x)) (f : ∀ x, E x)
    (o : ∀ x, Basis (Fin (s x)) ℚ (E x)) :=
  ∃ T : ∀ x, Set (Loop (O x)), ∃ k, Supply Γ o k T ∧
    ∃ w : ∀ x, Pair (Λ x) (z x) (e x) (f x),
      (∀ x, Cleared (Λ x) (z x) (k x) (w x).forward (w x).back) ∧
      Coordinates Γ o (fun x => z x^k x*(w x).forward)

theorem Passage.stock [∀ x, (I x).IsTwoSided]
    (u : Passage Γ Λ Ω π z h o b L)
    (O : ∀ x, Object (Λ x) (z x) (e x)) (W : ∀ x, Object (Λ x) (z x) (f x))
    (q : ∀ x, Corner.Input (Ω x) (π x (z x)) (b x) (d x) (r' x))
    (m : ∀ x, Forms.ProductBound (o x) (r x))
    (ii : ∀ x i, i ∈ I x ↔ π x i=0) (nil : ∀ x, I x^h x=⊥)
    (g : ∀ x, Corner.Cover (Λ x) (o x) (H x) (I x))
    (be : ∀ x, limited (o x) (B x) (e x)) (bf : ∀ x, limited (o x) (B x) (f x))
    (de : ∀ x, limited (b x) (C x) (π x (e x))) (df : ∀ x, limited (b x) (C x) (π x (f x)))
    (sh : Short Γ h) (sd : Small Γ.size d) (sr : Small Γ.size r) (st : Small Γ.size r')
    (bh : Small Γ.size H) (bb : Small Γ.size B) (bc : Small Γ.size C)
    (y : ∀ x, Pair (Λ x) (z x) (e x) (f x)) : Stock Γ O f o := by
  let n := fun x => finrank ℚ (part (π x (e x)))
  let N := fun x => room (t x) (n x) (r' x) (C x)
  let M := fun x => Local.total (n x) (Forms.limit (t x) (n x) (r' x)) (d x) (Forms.cap (n x) (N x))
  have a (x) : finrank ℚ (part (π x (f x)))=n x :=
    (StableOrder.equal_parts ((y x).push (π x))).symm
  have ns : Short Γ n := u.finish.size.mono fun x => Corner.dim (b x) _
  have sn : Small Γ.size N := Small.room u.finish.size ns st bc
  choose c v using fun x => Corner.basis (n:=n x) rfl (e:=π x (e x)) (by rw [← map_mul,(O x).idemp])
    ((u.reduction x).maps _ (O x).mem) (u.finish.integral x) (q x).product (de x)
  choose l w using fun x => Corner.basis (a x) (by rw [← map_mul,(W x).idemp])
    ((u.reduction x).maps _ (W x).mem) (u.finish.integral x) (q x).product (df x)
  obtain ⟨r₀,h₀,b₀,t₀⟩ := Small.graph u.finish.size ns st bc sd (M:=M) (fun _ => rfl)
  have t₁ := (Corner.timeBits_short u.finish.size ns h₀).bound.mono
    (fun x => Corner.time_size (t x) (n x) (b₀ x))
  exact u.present O W q ⟨ns,sn,sn.cap ns,v⟩ ⟨ns,sn,sn.cap ns,w⟩
    ⟨u.finish.size,ns,h₀.bound.mono b₀,sd,fun x => (q x).size⟩ (fun _ => rfl) b₀ t₀ m ii nil g be
    (u.start.limited bb (fun x => (O x).mem) be) (u.start.limited bb (fun x => (W x).mem) bf)
    (((Small.const 2).mul sh.small).mul t₁) (Small.samples u.start.size sh sr bb bh) y

end WilliamsSSE.Paper.Machine
end
