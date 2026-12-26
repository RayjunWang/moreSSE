import Paper.PerronDot
import Paper.IntegerSign

/-! # One column suffices for the primitive sign of a signed lag pair -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PerronTest
open Matrix Finset _root_.WilliamsSSE.Paper.Oscillation Perron
open _root_.WilliamsSSE.Paper.Orbit
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A : Matrix I I ℕ} {x y w : I → ℝ} {r : ℝ} {i : I}
  {a b h t q k m n d e : ℕ}
open Williams.PositiveDelay
variable {B : Matrix J J ℕ} {R : Matrix I J ℤ} {S : Matrix J I ℤ} {l : ℕ}

omit [Fintype J] [DecidableEq J] in
theorem positive_column (p : Normal A r w x i) (s : Plus ((ints A)^q) R) (j : J) :
    0 < (w ᵥ* Oscillation.cast R) j := by
  obtain ⟨n,t⟩ := s
  have ne : Nonempty I := ⟨i⟩
  rw [← pow_mul] at t
  have c : 0 < (w ᵥ* Oscillation.cast ((ints A)^(q*n)*R)) j := by
    apply sum_pos _ univ_nonempty
    intro v _
    apply mul_pos (p.weight.pos v)
    change 0 < (((ints A)^(q*n)*R) v j:ℝ)
    exact_mod_cast t v j
  rw [cast_mul,cast_pow,← vecMul_vecMul,power_left p.weight.mul,smul_vecMul,
    Pi.smul_apply,smul_eq_mul] at c
  exact pos_of_mul_pos_right c (pow_nonneg (zero_le_one.trans p.weight.rate) _)

theorem dichotomy (s : Signed (ints A) (ints B) R S l) (e : 0 < q)
    (g : ∀ i j, 0 < (A^q) i j) (v : ∀ i j, 0 < (B^q) i j) :
    Plus ((ints A)^q) R ∨ Plus ((ints A)^q) (-R) := by
  have p : l ≤ q*l := Nat.le_mul_of_pos_left l e
  have t := s.common_power (n:=l) (q:=q) (a:=q*l-l) (by omega)
  have c : Bright ((ints A)^q) := by
    rw [← ints_pow]
    intro i j
    change 0 < ((A^q) i j:ℤ)
    exact_mod_cast g i j
  have d : Bright ((ints B)^q) := by
    rw [← ints_pow]
    intro i j
    change 0 < ((B^q) i j:ℤ)
    exact_mod_cast v i j
  exact signs c d t.forward t.first t.second

theorem column_test [Nonempty I] (s : Signed (ints A) (ints B) R S l) (e : 0 < q)
    (g : ∀ i j, 0 < (A^q) i j) (v : ∀ i j, 0 < (B^q) i j)
    (a' : ∀ i j, A i j ≤ 2^a) (j : J) (b' : ∀ i, (R i j).natAbs ≤ 2^b) :
    dotTest A (fun i => R i j) a b = true ↔ Plus ((ints A)^q) R := by
  obtain ⟨r,w,x,i,p⟩ := normal e g
  rw [dot_test p g a' b']
  change 0 < (w ᵥ* Oscillation.cast R) j ↔ _
  refine ⟨fun h => ?_,fun f => positive_column p f j⟩
  rcases dichotomy s e g v with f|f
  · exact f
  have t := positive_column p f j
  have c : Oscillation.cast (-R) = -Oscillation.cast R := by
    ext l k
    simp [Oscillation.cast]
  rw [c,vecMul_neg,Pi.neg_apply] at t
  linarith

end WilliamsSSE.Paper.PerronTest
end
