import Paper.LagExplicit

/-! # Numeric functions bounded by a polynomial at every input length -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper

def Costed (f : ℕ → ℕ) : Prop :=
  ∃ p : Polynomial ℕ, ∀ n, f n ≤ p.eval n

namespace Costed
variable {f g : ℕ → ℕ}

theorem const (c : ℕ) : Costed (fun _ => c) :=
  ⟨Polynomial.C c,fun n => by simp⟩

theorem index : Costed (fun n => n) :=
  ⟨Polynomial.X,fun n => by simp⟩

theorem add (s : Costed f) (t : Costed g) : Costed (fun n => f n+g n) := by
  obtain ⟨p,a⟩ := s
  obtain ⟨q,b⟩ := t
  exact ⟨p+q,fun n => by rw [Polynomial.eval_add];exact Nat.add_le_add (a n) (b n)⟩

theorem mul (s : Costed f) (t : Costed g) : Costed (fun n => f n*g n) := by
  obtain ⟨p,a⟩ := s
  obtain ⟨q,b⟩ := t
  exact ⟨p*q,fun n => by rw [Polynomial.eval_mul];exact Nat.mul_le_mul (a n) (b n)⟩

theorem sub (s : Costed f) (c : ℕ) : Costed (fun n => f n-c) := by
  obtain ⟨p,a⟩ := s
  exact ⟨p,fun n => (Nat.sub_le _ _).trans (a n)⟩

theorem cutoff (s : Costed f) : Costed (fun n => WilliamsSSE.SG.cutoffAt (f n)) :=
  ((const 32).mul s).mul s

end Costed

end WilliamsSSE.Paper
end
