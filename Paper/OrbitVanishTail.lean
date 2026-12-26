import Paper.OrbitHankel

/-! # Detecting an eventually zero sequence in one finite window -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Finset
variable {l r : List ℂ} {a b : ℂ} {x y : Seq} {i j k n m d N R : ℕ}
  {A B C D K α : ℝ}

open Matrix
variable {c v u : Col k}

def Ends (x : Seq) := ∃ n, ∀ i ≥ n, x i = 0

theorem Ends.factor (p : Ends x) (a : ℂ) : Ends (Orbit.factor a x) := by
  obtain ⟨n,h⟩ := p
  exact ⟨n,fun i t => by rw [Orbit.factor,h _ (by omega),h _ t,mul_zero,sub_zero]⟩

theorem Kills.zero_after (p : Kills l x) (q : Ends x) : ∀ i ≥ l.length, x i = 0 := by
  induction l generalizing x with
  | nil => exact fun i _ => p i
  | cons a l ih =>
    have w := ih (x:=factor a x) p (q.factor a)
    have z (i : ℕ) (t : l.length ≤ i) : x (i+1) = a*x i := sub_eq_zero.mp (w _ t)
    rw [List.length_cons]
    intro i t
    by_cases e : a = 0
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      rw [z k (by omega),e,zero_mul]
    obtain ⟨m,b⟩ := q
    have s (n : ℕ) : x (i+n) = a^n*x i := by
      induction n with
      | zero => simp
      | succ n v => rw [← add_assoc,z _ (by omega),v,pow_succ',mul_assoc]
    exact (mul_eq_zero.mp ((s m).symm.trans (b _ (by omega)))).resolve_left (pow_ne_zero _ e)

theorem Kills.finite (p : Kills l x) (j : ℕ) (q : ∀ i, j ≤ i → i < j+l.length → x i = 0) :
    ∀ i ≥ j, x i = 0 := by
  obtain ⟨c,g⟩ := p.order
  have h : Recurs (fun i => x (j+i)) c := by
    intro i
    simp only [combo,← add_assoc]
    exact g _
  have b := h.unique (recurs_zero c) (fun i hi => q _ (by omega) (by omega))
  intro i hi
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hi
  exact congrFun b i

end WilliamsSSE.Paper.Orbit
end
