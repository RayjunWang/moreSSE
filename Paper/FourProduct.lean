import Paper.DelayFour
import Paper.WordMinimum
import Paper.WordPair

/-! # Both products of the three-letter word in the two-by-two example -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Words.Four
open Williams Williams.Components Williams.PositiveDelay Matrix
open WilliamsSSE.Signed (Mat)

def word : WilliamsSSE.Word :=
  let p := (2,Checks.flatten A₀,Checks.flatten (1 : Mat 2 2))
  [p,p,(1,Checks.flatten C₀,Checks.flatten C₀ᵀ)]

theorem pow_A (k : ℕ) : A₀ ^ (k+1) = (2:ℕ)^k • A₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,ih]
    ext i j
    simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.smul_apply,smul_eq_mul,A₀,mul_one,pow_succ]
    omega

theorem word_pair : inspect B₀ word A₀ = {(R₀,C₀ᵀ)} := by
  have a : C₀*C₀ᵀ = A₀ := by
    ext i j
    simp [A₀,C₀,Matrix.mul_apply]
  have b : C₀ᵀ*C₀ = B₀ := by
    ext i j
    simp [B₀,C₀,Matrix.mul_apply]
  have e : A₀ * (A₀ * C₀) = R₀ := by
    ext i j
    norm_num [A₀,C₀,R₀,Matrix.mul_apply,Fin.sum_univ_two]
  simp [word,inspect,Checks.rectangle_flatten,initial,a,b,attach,e]

theorem example_valid :
    ValidWord ⟨2,A₀⟩ ⟨1,B₀⟩ word ∧ word.length = 3 ∧
      Delay.Prescribes A₀ B₀ (ints R₀) 0 word := by
  have p : (R₀,C₀ᵀ) ∈ inspect B₀ word A₀ := by rw [word_pair]; simp
  exact ⟨(inspect_ok p).1,rfl,_,p,by simp [Delay.desired]⟩

end WilliamsSSE.Paper.Words.Four
end
