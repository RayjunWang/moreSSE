import Paper.Periods

/-!
# Baker's family, including the specified forward map

The signed inverse is written explicitly. The sign dichotomy from the
core theorem makes it nonnegative after a time delay.
-/
set_option autoImplicit false

namespace WilliamsSSE.Paper
open Williams Williams.Components Williams.PositiveDelay Matrix
open WilliamsSSE.Signed (Mat)

variable {m n k : ℕ} {A : Mat m m} {B : Mat n n} {U : Mat m n} {V : Matrix (Fin n) (Fin m) ℤ}

theorem signed_reverse [Nonempty (Fin n)] [Nonempty (Fin m)]
    (ha : Bright (ints A)) (hb : Bright (ints B)) (hu : Bright (ints U))
    (w : Williams.PositiveDelay.Signed (ints A) (ints B) (ints U) V k) :
    ∃ (d : ℕ) (R : Mat n m), Lag A B U R d := by
  rcases signs hb ha w.reverse w.second w.first with ⟨q,h⟩|⟨q,h⟩
  · refine ⟨0+q+k,natural (ints B ^ q * V),PositiveDelay.lag_iff.mp ?_⟩
    rw [ints_nat h.good]
    simpa only [pow_zero,Matrix.one_mul] using w.delay 0 q
  · have hp := h.mul hu
    obtain ⟨i⟩ := ‹Nonempty (Fin n)›
    have hn := hp i i
    rw [Matrix.mul_assoc,Matrix.neg_mul,w.second,Matrix.mul_neg,
      ← pow_add,Matrix.neg_apply] at hn
    exact False.elim ((not_lt_of_ge (hb.good.pow (q+k) i i)) (neg_pos.mp hn))

theorem primitive_positive [Nonempty (Fin m)] (ha : Bright (ints A)) :
    PrimitiveGraph A := by
  refine ⟨inferInstance,1,by decide,fun i j => ?_⟩
  rw [pow_one]
  have h := ha i j
  rw [ints_apply] at h
  omega

namespace Baker

def P (a : ℕ) : Mat 2 2 := !![1,a+1; a,1]
def Q (a : ℕ) : Mat 2 2 := !![1,a*(a+1); 1,1]
def R (a : ℕ) : Mat 2 2 := !![1,a+1; 1,a]
def S (a : ℕ) : Matrix (Fin 2) (Fin 2) ℤ := !![-(a:ℤ),(a:ℤ)+1; 1,-1]

theorem signed (a : ℕ) :
    Williams.PositiveDelay.Signed (ints (P a)) (ints (Q a)) (ints (R a)) (S a) 0 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [P,Q,R,S,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem determinant (a : ℕ) : Matrix.det (ints (R a)) = -1 := by
  simp [Matrix.det_fin_two, R]

theorem positive {a : ℕ} (h : 1 ≤ a) :
    Bright (ints (P a)) ∧ Bright (ints (Q a)) ∧ Bright (ints (R a)) := by
  refine ⟨?_,?_,?_⟩ <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    simp [P,Q,R] <;> positivity

/-- For every a at least one, the precise rectangular product is R Q^b. -/
theorem forward {a : ℕ} (h : 1 ≤ a) :
    ∃ b : ℕ, Action.Word (P a) (Q a) (R a * Q a ^ b) := by
  obtain ⟨hp,hq,hr⟩ := positive h
  obtain ⟨_,_,u⟩ := signed_reverse hp hq hr (signed a)
  have hp' := primitive_positive hp
  obtain ⟨b,v⟩ := all_periods hp' (primitive_positive hq) u (two_tail hp')
  refine ⟨b,?_⟩
  have he : ∀ i : ℕ, P a ^ i * R a = R a * Q a ^ i := by
    intro i
    induction i with
    | zero => simp
    | succ b ih =>
      rw [pow_succ,Matrix.mul_assoc,u.left,← Matrix.mul_assoc]
      rw [ih,pow_succ,Matrix.mul_assoc]
  rwa [he] at v

theorem equivalent {a : ℕ} (h : 1 ≤ a) : SSE ⟨2,P a⟩ ⟨2,Q a⟩ := by
  obtain ⟨_,w⟩ := forward h
  exact finite_word w (Equiv.refl _) (Equiv.refl _)

end Baker
end WilliamsSSE.Paper
