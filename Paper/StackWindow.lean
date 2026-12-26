import Paper.StackView

/-! # The top of the control stack and its inputs -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
namespace Bit
variable {s t r : List (X → ℕ)} {c d : X → ℕ} {m : ℕ}
variable {c₀ e₀ v₀ lim arg : X → ℕ}
open Binary (head tail push)

structure Window where
  r : ℕ
  e : ℕ
  v : ℕ
  a : ℕ
  m : ℕ

def viewAt (m : ℕ) (c : Snap) : Window :=
  ⟨tail c.control,c.env,c.value,(head c.control).unpair.2,m⟩

structure OpenWindow (n : X → ℕ) (s : List (X → ℕ)) (w : X → Window) : Prop where
  r : Easy n s fun x => (w x).r
  e : Easy n s fun x => (w x).e
  v : Easy n s fun x => (w x).v
  a : Easy n s fun x => (w x).a
  m : Easy n s fun x => (w x).m

theorem VisibleState.window {j : X → Snap} (h : VisibleState n s j) (p : Easy n s lim) :
    OpenWindow n s fun x => viewAt (lim x) (j x) :=
  ⟨h.control.tail,h.env,h.value,h.control.head.right,p⟩

end Bit

end WilliamsSSE.Paper.Machine
end
