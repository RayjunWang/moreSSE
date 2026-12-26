import Paper.RegisterGrid
import Paper.RegisterLabels
import Mathlib.Order.Filter.AtTopBot.Basic

/-! # Combining polynomial-width certificates -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}

open Filter

def View.after (Γ : View X) (v : Y → X) : View Y :=
  ⟨_,_,Γ.bound.after v,fun y => Γ.env (v y)⟩

theorem Short.after (p : Short Γ a) (v : Y → X) : Short (Γ.after v) (fun y => a (v y)) :=
  p.bound.after v

structure Badge (Γ : View X) where
  code : X → ℕ
  small : Small Γ.size code

namespace Badge

def view (c : Badge Γ) : View X := ⟨Γ.size,c.code,c.small,fun _ => []⟩

instance : Nonempty (Badge Γ) := ⟨⟨_,.const 0⟩⟩

def down {c d : Badge Γ} (t : Can d.view c.code) : Query d.view c.view :=
  ⟨id,fun _ => rfl,t,0,fun _ => rfl⟩

instance : Preorder (Badge Γ) where
  le c d := Can d.view c.code
  le_refl _ := Can.tag
  le_trans _ _ _ h k := Can.pull h (down k)

instance : IsDirectedOrder (Badge Γ) where
  directed c d :=
    ⟨⟨_,c.small.pair d.small⟩,
      Can.tag.left.congr fun _ => congrArg Prod.fst (Nat.unpair_pair _ _),
      Can.tag.right.congr fun _ => congrArg Prod.snd (Nat.unpair_pair _ _)⟩

theorem available (Γ : View X) (h : Small Γ.size a) :
    ∀ᶠ c : Badge Γ in atTop, Can c.view a :=
  eventually_ge_atTop (⟨_,h⟩ : Badge Γ)

theorem size (Γ : View X) : ∀ᶠ c : Badge Γ in atTop, Can c.view Γ.size :=
  available Γ Small.identity

theorem short (h : Short Γ a) : ∀ᶠ c : Badge Γ in atTop, Can c.view a :=
  available Γ h.small

theorem power (c : Badge Γ) (h : Short Γ a) : Short c.view a := h

end Badge

def Brief (Γ : View X) (r : X → ℤ) : Prop := ∀ᶠ c : Badge Γ in atTop, Signed c.view r

def Compact (Γ : View X) {m n : X → ℕ} (A : ∀ x, Matrix (Fin (m x)) (Fin (n x)) ℤ) : Prop :=
  ∀ᶠ c : Badge Γ in atTop, Entries c.view A

theorem Brief.onBadge {r : X → ℤ} {c : Badge Γ} (h : Signed c.view r) : Brief Γ r := by
  apply (eventually_ge_atTop c).mono
  intro d s
  exact h.pull (Badge.down s)

theorem Compact.onBadge {m n : X → ℕ} {A : ∀ x, Matrix (Fin (m x)) (Fin (n x)) ℤ}
    {c : Badge Γ} (h : Entries c.view A) : Compact Γ A := by
  apply (eventually_ge_atTop c).mono
  intro d s
  exact h.pull (Badge.down s)

end WilliamsSSE.Paper.Machine
end
