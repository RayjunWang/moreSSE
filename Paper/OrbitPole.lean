import Paper.OrbitHankel
import Paper.OrbitStride

/-! # A nondecaying exponential obeys the same least recurrence -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Finset
variable {l r : List ℂ} {a b : ℂ} {x y : Seq} {i j k n m d N R : ℕ}
  {A B C D K α : ℝ}

open Matrix
variable {c v u : Col k}

theorem Recurs.filter (p : Recurs x c) (l : List ℂ) : Recurs (apply l x) c := by
  rw [← filter_eq]
  exact p.combine _

theorem Recurs.scale (p : Recurs x c) (a : ℂ) : Recurs (fun i => a*x i) c := by
  intro i
  change a * x (i+k) = _
  rw [p,combo,mul_sum,combo]
  exact sum_congr rfl fun j _ => by rw [mul_assoc]

def geometric (a : ℂ) : Seq := fun i => a^i

theorem pole (p : Recurs x c) (q : Kills r x) (s : Large r) (t : x ≠ 0) :
    ∃ a ∈ r, Recurs (geometric a) c := by
  induction r generalizing x with
  | nil => exact (t (funext q)).elim
  | cons a r ih =>
    by_cases e : factor a x = 0
    · have g (i : ℕ) : x i = a^i * x 0 := by
        induction i with
        | zero => simp
        | succ i ih =>
          have u : x (i+1)-a*x i = 0 := congrFun e i
          rw [sub_eq_zero.mp u,ih,pow_succ',mul_assoc]
      have b : x 0 ≠ 0 := by
        intro h
        exact t (funext fun i => by rw [g i,h,mul_zero];rfl)
      have y : geometric a = fun i => (x 0)⁻¹*x i := by
        funext i
        rw [g i,mul_comm (a^i),inv_mul_cancel_left₀ b]
        rfl
      exact ⟨a,List.mem_cons_self,y ▸ p.scale (x 0)⁻¹⟩
    have z : Recurs (factor a x) c := p.filter [a]
    obtain ⟨b,w,r'⟩ := ih z q (fun a h => s a (List.mem_cons_of_mem _ h)) e
    exact ⟨b,List.mem_cons_of_mem _ w,r'⟩

theorem alternative (p : Recurs x c) (q : Kills (l++r) x) (s : Large r) :
    Kills l x ∨ ∃ a ∈ r, Recurs (geometric a) c := by
  by_cases t : apply l x = 0
  · exact .inl (fun i => congrFun t i)
  have z : Kills r (apply l x) := by
    intro i
    rw [← append,q i]
  exact .inr (pole (p.filter _) z s t)

end WilliamsSSE.Paper.Orbit
end
