import Paper.Products

/-! # A prescribed rectangle whose shortest word has three steps -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Words
open Williams Williams.Components Williams.PositiveDelay Matrix
open WilliamsSSE.Signed (Mat)
open scoped Classical
variable {m n r k l d : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat r r}
  {P : Mat m n} {Q : Mat n m} {U : Mat n r} {V : Mat r n}

namespace Four
def A₀ : Mat 2 2 := fun _ _ => 1
def B₀ : Mat 1 1 := fun _ _ => 2
def C₀ : Mat 2 1 := fun _ _ => 1
def R₀ : Mat 2 1 := fun _ _ => 4

theorem step : Products A₀ B₀ 1 C₀ C₀ᵀ := by
  apply Products.step <;> ext i j <;>
    norm_num [A₀,B₀,C₀,Matrix.mul_apply,Fin.sum_univ_two]

theorem upper : Products A₀ B₀ 3 R₀ C₀ᵀ := by
  have u : Products A₀ A₀ 1 A₀ 1 := .step (mul_one _) (one_mul _)
  have b : A₀ * (A₀ * C₀) = R₀ := by
    ext i j
    norm_num [A₀,C₀,R₀,Matrix.mul_apply,Fin.sum_univ_two]
  simpa only [Matrix.mul_one,b] using u.join (u.join step)

theorem lower {G : Mat 1 2} (p : Products A₀ B₀ k (R₀*B₀^d) G) : 3 ≤ k := by
  have y : 4 ∣ (A₀^k) 0 0 := by
    rw [← p.lag.first,Matrix.mul_assoc,Matrix.mul_apply,Fintype.sum_unique]
    exact dvd_mul_right 4 _
  by_contra! h
  interval_cases k <;> norm_num [A₀,pow_two,Matrix.mul_apply,Fin.sum_univ_two] at y

theorem minimum : IsLeast {k | ∃ d G, Products A₀ B₀ k (R₀ * B₀ ^ d) G} 3 ∧
    IsLeast {d | ∃ G, Products A₀ B₀ 3 (R₀ * B₀ ^ d) G} 0 := by
  have e : Products A₀ B₀ 3 (R₀ * B₀ ^ (0:ℕ)) C₀ᵀ := by
    simpa using upper
  exact ⟨⟨⟨0,_,e⟩,fun _ ⟨_,_,p⟩ => lower p⟩,⟨⟨_,e⟩,fun _ _ => Nat.zero_le _⟩⟩

end Four

end WilliamsSSE.Paper.Words
