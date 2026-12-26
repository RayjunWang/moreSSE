import Paper.RegisterOrder

/-! # Integral linear sections and quotient maps -/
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

theorem OrderData.project (d : OrderData Γ Λ o) (d' : OrderData Γ Ω b) (c : Coordinates Γ o z)
    (p : Small Γ.size a) (h : ∀ x i, π x (o x i) ∈ Ω x)
    (t : ∀ x i, Corner.limited (b x) (a x) (π x (o x i))) :
    Coordinates Γ b (fun x => π x (z x)) := by
  apply c.change d.size (fun x => (π x).toAddMonoidHom)
  intro Y v i
  exact (d'.after v).limited (p.after v) (fun y => h _ (i y)) (fun y => t _ (i y))

def sectionAt {t : ℕ} {D R : Type} [Ring D] [Ring R] [Algebra ℚ D] [Algebra ℚ R]
    (b : Basis (Fin t) ℚ R) (l : Fin t → D) (y : R) := ∑ i, b.repr y i • l i

theorem sectionAt_spec {t : ℕ} {D R : Type} [Ring D] [Ring R] [Algebra ℚ D] [Algebra ℚ R]
    {b : Basis (Fin t) ℚ R} {l : Fin t → D} {y : R}
    {Λ : Subring D} {Ω : Subring R} {π : D →+* R}
    (u : Forms.Integral Ω.toAddSubgroup b) (h : y ∈ Ω)
    (v : ∀ i, l i ∈ Λ) (w : ∀ i, π (l i)=b i) :
    sectionAt b l y ∈ Λ ∧ π (sectionAt b l y)=y := by
  unfold sectionAt
  constructor
  · apply Λ.sum_mem
    intro i _
    obtain ⟨k,eq⟩ := u.2 _ h i
    rw [eq]
    exact Corner.scaled_mem (v i) k
  · simp only [map_sum,map_rat_smul,w]
    exact b.sum_repr y

theorem OrderData.sectionAt {l : ∀ x, Fin (t x) → E x} {y : ∀ x, F x}
    (d : OrderData Γ Λ o) (d' : OrderData Γ Ω b) (c : Coordinates Γ b y)
    (p : Small Γ.size a) (h : ∀ x i, l x i ∈ Λ x)
    (w : ∀ x i, Corner.limited (o x) (a x) (l x i)) :
    Coordinates Γ o (fun x => Machine.sectionAt (b x) (l x) (y x)) := by
  apply Coordinates.combine (a:=fun x i => (b x).repr (y x) i) (b:=l) d'.size (fun v i => c v i)
  intro Y v i
  exact (d.after v).limited (p.after v) (fun a => h _ (i a)) (fun a => w _ (i a))

end WilliamsSSE.Paper.Machine
end
