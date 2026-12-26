import Paper.ReadableShift

/-! # Long multiplication by scanning shifts -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
variable {i j : X → ℕ} {S : X → Prop} {u : X → ℕ → ℕ}
open Finset

theorem Read.mul (p : Read Γ f) (q : Read Γ g) : Read Γ (fun x => f x*g x) := by
  obtain ⟨b,c,t⟩ := p.width
  have h : Stream Γ b (fun x i => 2^i*(digit (f x) i*g x)) := by
    intro Y Δ v i s _
    have r := Read.ite (p.access v s).zero (.lit 0) (q.pull v)
    refine Read.shl (r.congr ?_) s
    intro y
    have l := digit_le (f (v y)) (i y)
    rcases Nat.eq_zero_or_pos (digit (f (v y)) (i y)) with a|a
    · simp [a]
    · simp [show digit (f (v y)) (i y)=1 by omega]
  apply (h.sum c).congr
  intro x
  simp only [← mul_assoc,← sum_mul,digit_build,Nat.mod_eq_of_lt (t x)]

theorem Read.ifBit (p : Can Γ a) (s : ∀ x, a x ≤ 1) (q : Read Γ g) :
    Read Γ (fun x => if a x = 1 then g x else 0) := by
  apply (p.read.mul q).congr
  intro x
  have t := s x
  rcases Nat.eq_zero_or_pos (a x) with h|h
  · simp [h]
  · simp [show a x=1 by omega]

end WilliamsSSE.Paper.Machine
end
