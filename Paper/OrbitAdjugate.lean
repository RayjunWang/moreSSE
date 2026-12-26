import Paper.OrbitPole
import Paper.OrbitGrowing

/-! # A uniform block lower bound from the leading Hankel minor -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Finset
variable {l r : List ℂ} {a b : ℂ} {x y : Seq} {i j k n m d N R : ℕ}
  {A B C D K α : ℝ}

open Matrix
variable {c v u : Col k}

def init (y : Seq) (k : ℕ) : Col k := fun i => y i.val
def weights (x y : Seq) (k : ℕ) := (hankel x k).adjugate *ᵥ init y k

theorem reconstruction (p : Recurs x c) (q : Recurs y c) (i : ℕ) :
    combo x (weights x y k) i = (hankel x k).det * y i := by
  apply congrFun ((p.combine _).unique (q.scale _ ) _) i
  intro j hj
  rw [← hankel_vec x _ (⟨j,hj⟩ : Fin k),weights,mulVec_mulVec,mul_adjugate,
    smul_mulVec,one_mulVec]
  rfl

theorem combo_bound (p : ∀ j, ‖v j‖ ≤ A) (x : Seq) (i : ℕ) :
    ‖combo x v i‖ ≤ A * mass x i k := by
  rw [mass,← Fin.sum_univ_eq_sum_range (fun j => ‖x (i+j)‖),mul_sum]
  refine le_trans (norm_sum_le _ _) (sum_le_sum ?_)
  intro j _
  rw [norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (p _) (norm_nonneg _)

theorem weights_bound (t : ∀ i j, ‖(hankel x k).adjugate i j‖ ≤ A)
    (s : 1 ≤ B) (p : ‖a‖ ≤ B) (i : Fin k) :
    ‖weights x (geometric a) k i‖ ≤ k * (A * B^k) := by
  have w (j : Fin k) : ‖(hankel x k).adjugate i j * init (geometric a) k j‖ ≤ A*B^k := by
    rw [norm_mul,init,geometric,norm_pow]
    exact mul_le_mul (t _ _)
      ((pow_le_pow_left₀ (norm_nonneg _) p _).trans (pow_le_pow_right₀ s j.isLt.le))
      (by positivity) ((norm_nonneg _).trans (t i j))
  rw [weights,mulVec,dotProduct]
  refine (norm_sum_le _ _).trans ?_
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s:=univ) (fun j _ => w j)

theorem persistent (p : Recurs x c) (q : Recurs (geometric a) c)
    (h : 1 ≤ ‖a‖) (b : ‖a‖ ≤ B) (t : ∀ i j, ‖(hankel x k).adjugate i j‖ ≤ A)
    (z : 0 ≤ C) (e : 1 ≤ C*‖(hankel x k).det‖) :
    Persistent x k (C * (k * (A * B^k))) := by
  intro i
  have w := combo_bound (weights_bound t (h.trans b) b) x i
  rw [reconstruction p q,geometric,norm_mul,norm_pow] at w
  have v := le_mul_of_one_le_right (norm_nonneg (hankel x k).det) (one_le_pow₀ (n:=i) h)
  rw [mul_assoc]
  exact e.trans (mul_le_mul_of_nonneg_left (v.trans w) z)

end WilliamsSSE.Paper.Orbit
end
