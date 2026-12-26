import Paper.JourneyProbe

/-! # A uniform choice of an accessible endpoint -/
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

structure Pick (Γ : View X) {m : X → ℕ} (b : X → ℕ)
    (p : Prop) (F : ∀ x, Board (m x)) where
  dim : Qty Γ m
  width : Qty Γ b
  order : X → ℕ
  size : Qty Γ order
  fits : ∀ x, order x ≤ m x
  start : ∀ x, Point (m x) (b x)
  stop : ∀ x, Point (m x) (b x)
  first : Named Γ (fun x => keys (m x) (b x)) start
  last : Named Γ (fun x => keys (m x) (b x)) stop
  reach : ∀ x, Relation.ReflTransGen (Edge p) (start x) (stop x)
  matrix : ∀ x, Board (order x)
  read : Entries Γ matrix
  initial : ∀ x, dest (start x)=F x
  final : ∀ x, dest (stop x) = pad (fits x) (fits x) (matrix x)

variable {p : Prop} {Q : Goal} {F : ∀ x, Board (m x)}

theorem pick (a : Qty Γ m) (z : Qty Γ b) (f : Entries Γ F)
    (w : Checkable Q)
    (g : ∀ x, ∃ r, ∃ e : r ≤ m x, ∃ T : Board r, Q r T ∧ Found p (b x) (F x) (pad e e T)) :
    ∃ c : Pick Γ b p F, ∀ x, Q _ (c.matrix x) := by
  obtain ⟨t,i,h⟩ := select_witness (fun x => ids (m x) (b x))
    (S:=fun x t => Valid p Q (F x) t.1 t.2.1 t.2.2) (a.ids z)
    (fun x => valid (g x)) (fun v _ k => (a.pull v).probe (z.pull v) (f.pull v) p w k)
  let k := fun x => keys (m x) (b x)
  have c := Named.split (A:=fun x => Numbers.fin (m x+1)) (B:=fun x => (k x).pair (k x))
    i ((a.size z).mul (a.size z))
  have d := Named.split (A:=k) (B:=k) c.2 (a.size z)
  have e (x : X) : (t x).1.val ≤ m x := Nat.le_of_lt_succ (t x).1.isLt
  exact ⟨⟨a,z,_,⟨c.1,a.short.mono e⟩,e,_,_,d.1,d.2,fun x => (h x).2.2.1,_,
    (a.dest z d.2).leading e,fun x => (h x).1,fun x => (h x).2.1⟩,fun x => (h x).2.2.2⟩

theorem Pick.height (c : Pick Γ b p F) (x : X) :
    Pivot.Small (m x+(b x+b x)) (c.matrix x) := by
  have h := bounded (c.stop x)
  rw [c.final] at h
  intro i j
  have u := h (Fin.castLE (c.fits x) i) (Fin.castLE (c.fits x) j)
  rwa [pad_read] at u

end Journey

end WilliamsSSE.Paper.Machine
end
