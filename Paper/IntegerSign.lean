import Paper.PerronWeight

/-!
# The row-sum test on the original integer data

No eigenvector is required as input and no eigenvalue arithmetic is
used in the test. Every row gives the same strict sign.
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Oscillation
open Williams.PositiveDelay Matrix Perron
variable {I J E : Type}

def cast (R : Matrix I J ℤ) : Matrix I J ℝ := R.map (Int.castRingHom ℝ)

theorem cast_mul [Fintype J] (R : Matrix I J ℤ) (S : Matrix J E ℤ) :
    cast (R*S) = cast R * cast S := Matrix.map_mul

theorem cast_ints (P : Matrix I I ℕ) : cast (ints P) = realM P := by
  ext i j
  change ((P i j : ℤ) : ℝ) = (P i j : ℝ)
  simp

theorem cast_pow [Fintype I] [DecidableEq I] (P : Matrix I I ℕ) (l : ℕ) :
    cast (ints P ^ l) = realM P ^ l := by
  rw [← ints_pow,cast_ints,realM_pow]

theorem cast_step [Fintype I] [Fintype J] (P : Matrix I I ℕ) (Q : Matrix J J ℕ)
    (R : Matrix I J ℤ) (e : ints P * R = R * ints Q) :
    realM P * cast R = cast R * realM Q := by
  rw [← cast_ints P,← cast_ints Q,← cast_mul,e,cast_mul]

theorem cast_size {R : Matrix I J ℤ} {b : ℕ} (e : ∀ i j, |R i j| ≤ 2^b) (i : I) (j : J) :
    |cast R i j| ≤ 2^b := by
  change |(R i j : ℝ)| ≤ 2^b
  exact_mod_cast e i j

variable [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype J] [DecidableEq J] [Nonempty J]

def time (I J : Type) [Fintype I] [Fintype J] (q K b : ℕ) :=
  q * samples (Fintype.card I) K (Fintype.card J) b

def rowTest (P : Matrix I I ℕ) (R : Matrix I J ℤ) (q K b : ℕ) (i : I) : ℤ :=
  ∑ j, (ints P ^ time I J q K b * R) i j

omit [Nonempty I] [DecidableEq J] [Nonempty J] in
theorem cast_rowTest (P : Matrix I I ℕ) (R : Matrix I J ℤ) (q K b : ℕ) (i : I) :
    (rowTest P R q K b i : ℝ) =
    ((realM P ^ time I J q K b * cast R) *ᵥ fun _ => 1) i := by
  rw [← cast_pow,← cast_mul]
  simp [mulVec,dotProduct,rowTest,cast]

variable {P : Matrix I I ℕ} {Q : Matrix J J ℕ} {R : Matrix I J ℤ} {S : Matrix J I ℤ}
  {q K b l : ℕ}

theorem integer_sign (h : Williams.PositiveDelay.Signed (ints P) (ints Q) R S l)
    (hq : 0 < q) (p : ∀ i j, 0 < (P^q) i j) (u : ∀ i j, 0 < (Q^q) i j)
    (k : ∀ i j, (P^q) i j ≤ K) (hr : ∀ i j, |R i j| ≤ 2^b)
    (hs : ∀ i j, |S i j| ≤ 2^b) :
    ∃ (r : ℝ) (w : I → ℝ) (y : J → ℝ) (d d' : ℝ),
      Weight (realM P) w r ∧ Weight (realM Q) y r ∧
      w ᵥ* cast R = d • y ∧ y ᵥ* cast S = d' • w ∧ d*d'=r^l ∧
      ((Fintype.card I:ℝ)*2^b)⁻¹ ≤ |d| ∧
      ∀ i, 0 < d * (rowTest P R q K b i : ℝ) := by
  obtain ⟨r,w,x,j,a⟩ := normal hq p
  obtain ⟨s,y,_,_,z⟩ := normal hq u
  have lo (i j : I) : 1 ≤ (realM P ^ q) i j := by
    rw [realM_pow]
    change (1:ℝ) ≤ (P^q) i j
    exact_mod_cast p i j
  have hi (i j : I) : (realM P ^ q) i j ≤ (K:ℝ) := by
    rw [realM_pow]
    change ((P^q) i j:ℝ) ≤ K
    exact_mod_cast k i j
  have pos (i j : J) : 0 < (realM Q ^ q) i j := by
    rw [realM_pow]
    change (0:ℝ) < (Q^q) i j
    exact_mod_cast u i j
  have left : cast R * cast S = (realM P)^l := by rw [← cast_mul,h.first,cast_pow]
  have right : cast S * cast R = (realM Q)^l := by rw [← cast_mul,h.second,cast_pow]
  obtain ⟨e,d,d',v,t,c,w₀,sign⟩ := real_sign (fun i j => Nat.cast_nonneg _)
    (fun i j => Nat.cast_nonneg _) a.weight z.weight a.pos a.eigen j a.top a.le lo hi pos
    (cast_step _ _ _ h.forward) (cast_step _ _ _ h.reverse) left right (cast_size hr) (cast_size hs)
  subst s
  refine ⟨r,w,y,d,d',a.weight,z.weight,v,t,c,w₀,fun i => ?_⟩
  rw [cast_rowTest]
  exact sign i

end WilliamsSSE.Paper.Oscillation
end
