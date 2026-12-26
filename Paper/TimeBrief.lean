import Paper.TimeTest

/-! # Short parameters and uniform finite families -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}

structure Brief (Γ : View X) (f : X → ℕ) : Prop where
  can : Can Γ f
  short : Short Γ f

theorem Can.sizeBrief (p : Can Γ f) : Brief Γ (fun x => (f x).size) :=
  ⟨p.size,p.length⟩

namespace Brief

theorem congr (p : Brief Γ f) (e : ∀ x, f x=g x) : Brief Γ g := funext e ▸ p

theorem lit (k : ℕ) : Brief Γ (fun _ => k) := ⟨.lit k,.const k⟩

theorem pull (p : Brief Γ f) (v : Query Δ Γ) : Brief Δ (fun y => f (v y)) :=
  ⟨p.can.pull v,p.short.pull v⟩

theorem add (p : Brief Γ f) (q : Brief Γ g) : Brief Γ (fun x => f x+g x) :=
  ⟨p.can.add q.can,p.short.add q.short⟩

theorem mul (p : Brief Γ f) (q : Brief Γ g) : Brief Γ (fun x => f x*g x) :=
  ⟨p.can.mul q.can,p.short.mul q.short⟩

theorem sub (p : Brief Γ f) (q : Can Γ g) : Brief Γ (fun x => f x-g x) :=
  ⟨p.can.sub q,p.short.mono fun _ => Nat.sub_le ..⟩

theorem div (p : Brief Γ f) (q : Can Γ g) : Brief Γ (fun x => f x/g x) :=
  ⟨p.can.div q,p.short.mono fun _ => Nat.div_le_self ..⟩

theorem pow (p : Brief Γ f) (k : ℕ) : Brief Γ (fun x => f x^k) := by
  induction k with
  | zero => exact (lit 1).congr fun _ => (pow_zero ..).symm
  | succ k ih => exact (ih.mul p).congr fun _ => (pow_succ ..).symm

end Brief

theorem Can.power (p : Can Γ f) (q : Brief Γ g) : Can Γ (fun x => f x^g x) :=
  p.pow q.can q.short

abbrev Positions {X : Type} (a : X → ℕ) := Σ x : X, Fin (a x)

def items (p : Can Γ a) : View (Positions a) :=
  let k : Small (fun z : Positions a => Γ.size z.1) (fun z => z.2.val) :=
    (p.bound.after Sigma.fst).mono fun z => z.2.isLt.le
  ⟨_,_,(Γ.bound.after Sigma.fst).pair k⟩

def origin (p : Can Γ a) : Query (items p) Γ :=
  ⟨Sigma.fst,fun _ => rfl,
    Can.tag.left.congr fun _ => congrArg Prod.fst (Nat.unpair_pair _ _)⟩

theorem index (p : Can Γ a) : Can (items p) (fun z => z.2.val) :=
  Can.tag.right.congr fun _ => congrArg Prod.snd (Nat.unpair_pair _ _)

def Query.item (v : Query Δ Γ) (p : Can Γ a) {i : Y → ℕ}
    (k : Can Δ i) (d : ∀ y, i y < a (v y)) : Query Δ (items p) :=
  ⟨fun y => ⟨v y,i y,d y⟩,v.same,v.read.pair k⟩

end WilliamsSSE.Paper.Fast
end
