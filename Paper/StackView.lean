import Paper.StackChoice

/-! # Selecting the next register configuration -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
namespace Bit
variable {s t r : List (X → ℕ)} {c d : X → ℕ} {m : ℕ}
variable {c₀ e₀ v₀ lim arg : X → ℕ}
open Binary (head tail push)

structure VisibleState (n : X → ℕ) (s : List (X → ℕ)) (a : X → Snap) : Prop where
  control : Easy n s fun x => (a x).control
  env : Easy n s fun x => (a x).env
  value : Easy n s fun x => (a x).value

inductive Options (n : X → ℕ) (s : List (X → ℕ)) : (X → List Snap) → Prop
  | nil : Options n s fun _ => []
  | cons {u : X → Snap} {t} (h : VisibleState n s u) (v : Options n s t) :
      Options n s fun x => u x::t x

theorem Options.read {t : X → List Snap} (h : Options n s t) (p : Easy n s f) :
    VisibleState n s fun x => (t x)[f x]?.getD blank := by
  induction h generalizing f with
  | nil =>
    constructor <;> apply (Easy.lit 0).congr <;> intro x <;> simp [blank]
  | cons a _ ih =>
    have q := ih p.dec
    constructor
    · apply (p.ite a.control q.control).congr
      intro x
      cases f x <;> simp
    · apply (p.ite a.env q.env).congr
      intro x
      cases f x <;> simp
    · apply (p.ite a.value q.value).congr
      intro x
      cases f x <;> simp

theorem VisibleState.branch {u w : X → Snap} (p : Easy n s f)
    (a : VisibleState n s u) (b : VisibleState n s w) :
    VisibleState n s fun x => if f x=0 then u x else w x := by
  constructor
  · exact (p.ite a.control b.control).congr fun _ => by split <;> rfl
  · exact (p.ite a.env b.env).congr fun _ => by split <;> rfl
  exact (p.ite a.value b.value).congr fun _ => by split <;> rfl

end Bit

end WilliamsSSE.Paper.Machine
end
