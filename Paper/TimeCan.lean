import Paper.TimeDivision

/-! # Binary inputs and polynomial-time operations -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}

structure View (X : Type) where
  size : X → ℕ
  tag : X → ℕ
  bound : Small size tag

structure Can (Γ : View X) (f : X → ℕ) : Prop where
  program : Quick Γ.size [Γ.tag] f

abbrev Short (Γ : View X) := Tiny Γ.size

variable {Γ : View X} {Δ : View Y} {Θ : View Z}

namespace Can

theorem bound (v : Can Γ f) : Small Γ.size f := v.program.bound

theorem congr (h : Can Γ f) (e : ∀ x, f x=g x) : Can Γ g := funext e ▸ h

theorem compute (v : Can Γ f) : Polytime Γ.size Γ.tag f := v.program.compute Γ.bound

theorem tag : Can Γ Γ.tag := ⟨.here Γ.bound⟩

theorem lit (c : ℕ) : Can Γ (fun _ => c) := ⟨.lit c⟩

theorem add (p : Can Γ a) (q : Can Γ b) : Can Γ (fun x => a x+b x) :=
  ⟨p.program.add q.program⟩

theorem mul (p : Can Γ a) (q : Can Γ b) : Can Γ (fun x => a x*b x) :=
  ⟨p.program.mul q.program⟩

theorem sub (p : Can Γ a) (q : Can Γ b) : Can Γ (fun x => a x-b x) :=
  ⟨p.program.sub q.program⟩

theorem div (p : Can Γ a) (q : Can Γ b) : Can Γ (fun x => a x/b x) :=
  ⟨p.program.div q.program⟩

theorem mod (p : Can Γ a) (q : Can Γ b) : Can Γ (fun x => a x%b x) :=
  ⟨p.program.mod q.program⟩

theorem pow (p : Can Γ a) (q : Can Γ b) (h : Tiny Γ.size b) :
    Can Γ (fun x => a x^b x) := ⟨p.program.power q.program h⟩

theorem pair (p : Can Γ a) (q : Can Γ b) : Can Γ (fun x => Nat.pair (a x) (b x)) :=
  ⟨p.program.pair q.program⟩

theorem left (p : Can Γ a) : Can Γ (fun x => (a x).unpair.1) :=
  ⟨p.program.fst⟩

theorem right (p : Can Γ a) : Can Γ (fun x => (a x).unpair.2) :=
  ⟨p.program.snd⟩

theorem size (v : Can Γ f) : Can Γ (fun x => (f x).size) := ⟨v.program.size⟩

theorem length (v : Can Γ f) : Short Γ (fun x => (f x).size) := small_size v.bound

end Can

end WilliamsSSE.Paper.Fast
end
