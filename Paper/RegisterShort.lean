import Paper.RegisterEvaluate

/-! # Polynomial sizes and singly exponential counters -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
variable {d m k r : X → ℕ}

/-- Polynomial value, as opposed to polynomial register width. -/
def Short (Γ : View X) (a : X → ℕ) := Small Γ.size fun x => 2^a x

theorem Short.iff : Short Γ a ↔ ∃ p : Polynomial ℕ, ∀ x, a x ≤ p.eval (Γ.size x) := by
  unfold Short Small
  simp only [Nat.pow_le_pow_iff_right (by decide : 1<2)]

theorem Short.index : Short Γ Γ.size :=
  Short.iff.mpr ⟨Polynomial.X,fun _ => by simp⟩

theorem Short.const (k : ℕ) : Short Γ (fun _ => k) := Small.const _

theorem Short.bound (q : Short Γ a) : Small Γ.size (fun x => 2^a x) := q

theorem Short.small (q : Short Γ a) : Small Γ.size a :=
  q.bound.mono fun _ => Nat.lt_two_pow_self.le

theorem Short.pull (q : Short Γ a) (v : Query Δ Γ) : Short Δ (fun y => a (v y)) :=
  q.bound.pull v

theorem Short.mono (v : Short Γ a) (t : ∀ x, b x ≤ a x) : Short Γ b :=
  v.bound.mono fun x => Nat.pow_le_pow_right (by decide) (t x)

theorem Short.add (v : Short Γ a) (q : Short Γ b) : Short Γ (fun x => a x+b x) :=
  (v.bound.mul q.bound).mono fun _ => (pow_add ..).le

theorem Short.mul (v : Short Γ a) (q : Short Γ b) : Short Γ (fun x => a x*b x) := by
  obtain ⟨p,w⟩ := Short.iff.mp v
  obtain ⟨r,h⟩ := Short.iff.mp q
  exact Short.iff.mpr ⟨p*r,fun x => by rw [eval_mul];exact Nat.mul_le_mul (w x) (h x)⟩

theorem Small.pow (s : Small Γ.size a) (q : Short Γ k) :
    Small Γ.size (fun x => a x^k x) := by
  obtain ⟨p,t⟩ := s
  obtain ⟨r,h⟩ := Short.iff.mp q
  refine ⟨p*r,fun x => ?_⟩
  rw [eval_mul,pow_mul]
  exact (Nat.pow_le_pow_left (t x) _).trans (Nat.pow_le_pow_right (by simp) (h x))

theorem Can.power (s : Can Γ a) (p : Can Γ k) (t : Short Γ k) :
    Can Γ (fun x => a x^k x) := s.pow p (s.bound.pow t)

theorem Can.length (p : Can Γ a) : Short Γ (fun x => Machine.levels (a x)) := p.upper.bound

theorem Short.count (r : Can Γ Γ.size) (v : Short Γ a)
    (h : ∀ {Y : Type} {Δ : View Y} (w : Query Δ Γ) {i : Y → ℕ},
      Can Δ i → Test Δ (fun y => a (w y)=i y)) : Can Γ a := by
  obtain ⟨p,t⟩ := Short.iff.mp v
  exact Can.supplied t (r.polynomial p) fun w _ c _ => h w c

end WilliamsSSE.Paper.Machine
end
