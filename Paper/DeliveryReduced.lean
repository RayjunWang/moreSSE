import Paper.DeliveryStock

/-! # Access to a short section of the trace quotient -/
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
open StableOrder
open WilliamsSSE.Order (regular)
variable {ρ : ∀ x, E x →ₐ[ℚ] F x} {q : X → ℕ}

theorem reduce_passage
    (p : OrderData Γ Λ o) (c : Coordinates Γ o z)
    (m : ∀ x, Reduced (Λ x) (ρ x) (I x) (o x) (b x) (α x))
    (u : ∀ x, Reduction (Λ x) (imageRing (Λ x) (ρ x))
      (ρ x).toRingHom (z x) (s x+1))
    (a : Short Γ t) (r : Short Γ α) (h : ∀ x y, Commute (ρ x (z x)) y) :
    ∃ L, Passage Γ Λ (fun x => imageRing (Λ x) (ρ x)) (fun x => (ρ x).toRingHom)
      z (fun x => s x+1) o b L := by
  have w : OrderData Γ (fun x => imageRing (Λ x) (ρ x)) b :=
    ⟨a,fun x => (m x).integral,_,(qTableBits_short p.size a r).bound,fun x => (m x).product⟩
  choose L f g l using fun x => (m x).section_bound
  refine ⟨L,p,w,u,h,c,?_,f,g,_,(sectionBits_short p.size a r).bound,l⟩
  refine p.project w c (imageBits_short p.size a r (.const 0)).bound
    (fun x i => (u x).maps _ ((p.integral x).1 i)) ?_
  intro x i
  apply (m x).limit
  intro j
  simp [Finsupp.single_apply]
  split <;> norm_num

theorem take_stock [∀ x, FiniteDimensional ℚ (E x)] [∀ x, FiniteDimensional ℚ (F x)]
    [∀ x, (I x).IsTwoSided]
    (v : ∀ x, WilliamsSSE.Order.Reduction (ρ x) 1 (regular (E x)))
    (ii : ∀ x y, y ∈ I x ↔ ρ x y=0)
    (p : OrderData Γ Λ o) (c : Coordinates Γ o z)
    (m : ∀ x, Forms.ProductBound (o x) (2^α x))
    (r : Short Γ α) (h : Short Γ β)
    (le : ∀ x, limited (o x) (2^β x) (e x)) (lf : ∀ x, limited (o x) (2^β x) (f x))
    (O : ∀ x, Object (Λ x) (z x) (e x)) (W : ∀ x, Object (Λ x) (z x) (f x))
    (a : ∀ x, ∃ y, y*z x=1) (j : ∀ x, z x ∈ Λ x) (d₀ : ∀ x, 0<d x) (ds : Small Γ.size d)
    (scalar : ∀ x, ∃ u ∈ Λ x, z x*u=d x^q x • (1:E x))
    (y : ∀ x, Pair (Λ x) (z x) (e x) (f x)) :
    Stock Γ O f o := by
  let t := fun x => finrank ℚ (F x)
  have n (x) : finrank ℚ (E x)=s x := by simpa using finrank_eq_card_basis (o x)
  have st : Short Γ t := p.size.mono fun x => (shrink (v x)).trans_eq (n x)
  have nil (x) := vanish (v x) (ii x) (n x)
  have red (x) := project_clock (O x).central (a x) (j x) (ii x) (nil x)
  choose b k using fun x => reduce_basis (v x) (p.integral x) (m x) (ii x) (n:=t x) rfl
  have inp (x) := project_data (v x) (k x) (O x).central (j x) (d₀ x) (scalar x)
  obtain ⟨L,u⟩ := reduce_passage p c k red st r (fun x => (inp x).central)
  exact u.stock (I:=I) O W inp m ii nil (fun x => (k x).cover) le lf
    (fun x => (k x).limit (le x)) (fun x => (k x).limit (lf x))
    (p.size.add (.const 1)) ds r.bound (qTableBits_short p.size st r).bound
    (coverBits_short p.size r).bound h.bound (imageBits_short p.size st r h).bound y

end WilliamsSSE.Paper.Machine
end
