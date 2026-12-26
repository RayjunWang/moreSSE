import Paper.OrbitMass

/-! # The forward filter costs at most a factor two per root -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Finset
variable {l r : List ℂ} {a b : ℂ} {x y : Seq} {i j k n m d N R : ℕ}
  {A B C D K α : ℝ}


def Small (K : ℝ) (l : List ℂ) := ∀ a ∈ l, K * ‖a‖ ≤ K-2

theorem Small.tail (p : Small K (a::l)) : Small K l :=
  fun b w => p b (List.mem_cons_of_mem _ w)

theorem Small.head (p : Small K (a::l)) : K * ‖a‖ ≤ K-2 := p a List.mem_cons_self

theorem Small.unit (p : Small K (a::l)) (h : 2 ≤ K) : ‖a‖ ≤ 1 := by
  have k : 0 < K := by linarith
  apply le_of_mul_le_mul_left _ k
  linarith only [p.head]

theorem factor_le (p : ‖a‖ ≤ 1) (x : Seq) (i : ℕ) :
    ‖factor a x i‖ ≤ ‖x (i+1)‖ + ‖x i‖ := by
  apply le_trans (norm_sub_le _ _)
  rw [norm_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) p)

theorem mass_le (p : ‖a‖ ≤ 1) (x : Seq) (i n : ℕ) :
    mass (factor a x) i n ≤ 2*mass x i (n+1) := by
  have s := sum_le_sum (s:=range n) (fun j _ => factor_le p x (i+j))
  rw [sum_add_distrib] at s
  have e (j : ℕ) : i+j+1=i+1+j := by omega
  simp only [e] at s
  rw [two_mul]
  exact s.trans (add_le_add (mono x (by omega) (by omega)) (mono x le_rfl (by omega)))

theorem forward (h : 2 ≤ K) (p : Small K l) (x : Seq) (i n : ℕ) :
    mass (apply l x) i n ≤ 2^l.length * mass x i (n+l.length) := by
  induction l generalizing x with
  | nil => simp [apply]
  | cons a l ih =>
    rw [apply,List.length_cons,pow_succ,mul_assoc,← Nat.add_assoc]
    exact (ih p.tail _).trans (mul_le_mul_of_nonneg_left (mass_le (p.unit h) _ _ _) (by positivity))

def Seed (x : Seq) (n : ℕ) (A : ℝ) := ∀ i < n, ‖x i‖ ≤ A

theorem Seed.next (p : Seed x (n+1) A) (h : ‖a‖ ≤ 1) : Seed (factor a x) n (2*A) := by
  intro i e
  rw [two_mul]
  exact (factor_le h x i).trans (add_le_add (p _ (by omega)) (p _ (by omega)))

end WilliamsSSE.Paper.Orbit
end
