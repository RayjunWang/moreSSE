import Paper.RegisterRight

/-! # Matrix actions and powers in the coordinate basis -/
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

theorem Coordinates.basis (o : ∀ x, Basis (Fin (s x)) ℚ (E x)) (i : ∀ x, Fin (s x)) :
    Coordinates Γ o (fun x => o x (i x)) := by
  intro Y v j
  simp only [Basis.repr_self,Finsupp.single_apply]
  exact (Ratio.integer (Brief.ite (P:=fun y => i (v y)=j y) (.lit 1) (.lit 0))).congr
    fun _ => by simp

theorem OrderData.action (d : OrderData Γ Λ o) (t : Coordinates Γ o z)
    (m : ∀ x, z x ∈ Λ x) : Action Γ o z := by
  refine ⟨fun x => rightTable (o x) (z x),Compact.make d.size d.size ?_,?_⟩
  · let v (a : Grid s s) := a.1.1
    have k := d.after v
    exact (k.mul (Coordinates.basis _ (fun a => a.2)) (t.after v)).floor k.integral
      (fun a => (Λ (v a)).mul_mem ((k.integral a).1 _) (m _)) (fun a => a.1.2)
  · exact fun x => Local.on_grid (d.integral x) (d.integral x)
      (fun _ h => (Λ x).mul_mem h (m x))

namespace Action

theorem congr (p : Action Γ o z) (e : ∀ x, z x=w x) : Action Γ o w := funext e ▸ p

theorem after (p : Action Γ o z) (v : Y → X) :
    Action (Γ.after v) (fun y => o (v y)) (fun y => z (v y)) := by
  obtain ⟨_,t,h⟩ := p
  exact ⟨_,t.after v,fun _ => h _⟩

theorem run (p : Action Γ o z) (h : Coordinates Γ o w) (l : Short Γ s) :
    Coordinates Γ o (fun x => w x*z x) := by
  obtain ⟨U,t,g⟩ := p
  intro Y v i
  simp only [right_apply,← g,Forms.rational_apply]
  apply Ratio.sumFin (l.after v)
  intro Z r j
  exact (Ratio.integer ((t.store l l) (v ∘ r) (fun a => i (r a)) j)).mul (h (v ∘ r) j)

theorem mul (p : Action Γ o z) (q : Action Γ o w) (l : Short Γ s) :
    Action Γ o (fun x => z x*w x) := by
  obtain ⟨_,t,h⟩ := p
  obtain ⟨_,u,g⟩ := q
  exact ⟨_,u.mul t l,fun x => by rw [map_mul,h,g,op_mul,map_mul]⟩

theorem pow (p : Action Γ o z) (k : Small Γ.size a) (l : Short Γ s) :
    Action Γ o (fun x => z x^a x) := by
  obtain ⟨_,t,h⟩ := p
  exact ⟨_,t.pow k l,fun x => by rw [map_pow,h,op_pow,map_pow]⟩

end Action

end WilliamsSSE.Paper.Machine
end
