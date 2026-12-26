import Paper.RegisterCode

/-! # Combining bounded computations -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}

namespace Can

theorem of_run {u : Term} (s : Small Γ.size a) (r : ∀ x, Run (a x) (Γ.env x) u (Γ.tag x) (f x)) :
    Can Γ f := by
  obtain ⟨p,t⟩ := s
  exact ⟨u,p,fun x => (r x).mono (t x)⟩

theorem programs (v : Can Γ f) :
    ∃ u : Term, ∃ k, Small Γ.size k ∧ ∀ x, Run (k x) (Γ.env x) u (Γ.tag x) (f x) := by
  obtain ⟨u,p,s⟩ := v
  exact ⟨u,fun x => 2^p.eval (Γ.size x),⟨p,fun _ => le_rfl⟩,s⟩

theorem bound (v : Can Γ f) : Small Γ.size f := by
  obtain ⟨_,p,u⟩ := v
  exact ⟨p,fun x => (u x).out⟩

theorem congr (h : Can Γ f) (e : ∀ x, f x = g x) : Can Γ g := funext e ▸ h

theorem tag : Can Γ Γ.tag := of_run Γ.bound (fun _ => .input le_rfl)

theorem lit (c : ℕ) : Can Γ (fun _ => c) :=
  of_run (Γ.bound.add (.const c)) fun _ => .lit (Nat.le_add_right ..) (Nat.le_add_left ..)

theorem binary (o : Op) (p : Can Γ a) (q : Can Γ b)
    (b₀ : Small Γ.size fun x => o.apply (a x) (b x)) :
    Can Γ fun x => o.apply (a x) (b x) := by
  obtain ⟨u,k,t,r⟩ := p.programs
  obtain ⟨v,m,l,s⟩ := q.programs
  refine of_run ((t.add l).add b₀) (fun x => .binary o ((r x).mono ?_) ((s x).mono ?_) ?_)
  all_goals omega

theorem add (p : Can Γ a) (q : Can Γ b) : Can Γ (fun x => a x+b x) :=
  binary .add p q (p.bound.add q.bound)

theorem mul (p : Can Γ a) (q : Can Γ b) : Can Γ (fun x => a x*b x) :=
  binary .mul p q (p.bound.mul q.bound)

theorem sub (p : Can Γ a) (q : Can Γ b) : Can Γ (fun x => a x-b x) :=
  binary .sub p q (p.bound.mono fun _ => Nat.sub_le ..)

theorem div (p : Can Γ a) (q : Can Γ b) : Can Γ (fun x => a x/b x) :=
  binary .div p q (p.bound.mono fun _ => Nat.div_le_self ..)

theorem mod (p : Can Γ a) (q : Can Γ b) : Can Γ (fun x => a x%b x) :=
  binary .mod p q (p.bound.mono fun _ => Nat.mod_le ..)

theorem pow (p : Can Γ a) (q : Can Γ b) (h : Small Γ.size (fun x => a x^b x)) :
    Can Γ (fun x => a x^b x) := binary .pow p q h

theorem pair (p : Can Γ a) (q : Can Γ b) : Can Γ (fun x => Nat.pair (a x) (b x)) :=
  binary .pair p q (p.bound.pair q.bound)

theorem left (p : Can Γ a) : Can Γ (fun x => (a x).unpair.1) :=
  binary .left p (lit 0) (p.bound.mono fun _ => Nat.unpair_left_le ..)

theorem right (p : Can Γ a) : Can Γ (fun x => (a x).unpair.2) :=
  binary .right p (lit 0) (p.bound.mono fun _ => Nat.unpair_right_le ..)

end Can

end WilliamsSSE.Paper.Machine
end
