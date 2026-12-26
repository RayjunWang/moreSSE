import Paper.OrbitFinite

/-! # Products of two eigenlines and complex conjugation -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Matrix Finset
variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
  {d k m n r i j : ℕ} {a b z : ℂ}
  {V W : Matrix I I ℂ} {M P : Matrix I I ℤ}
  {x y : I → ℂ} {u v : J → ℂ}

def pairLine (x : I → ℂ) (u : J → ℂ) (j : I × J) := x j.1 * u j.2
def pairOp (M : Matrix I I ℤ) (N : Matrix J J ℤ) : Matrix (I × J) (I × J) ℤ :=
  of fun i j => M i.1 j.1 * N i.2 j.2

omit [Fintype I] [Fintype J] in
theorem pair_ne_zero (p : x ≠ 0) (q : u ≠ 0) : pairLine x u ≠ 0 := by
  obtain ⟨i,h⟩ := Function.ne_iff.mp p
  obtain ⟨j,r⟩ := Function.ne_iff.mp q
  exact fun s => mul_ne_zero h r (congrFun s (i,j))

theorem Rep.tensor (p : Rep x a m) (q : Rep u b n) :
    Rep (pairLine x u) (a*b) (m*n) := by
  obtain ⟨M,h,w⟩ := p
  obtain ⟨N,t,r⟩ := q
  refine ⟨pairOp M N,?_,?_⟩
  · intro i j
    rw [pairOp,of_apply,Int.natAbs_mul]
    exact Nat.mul_le_mul (h ..) (t ..)
  funext j
  calc
    _ = (liftInt M *ᵥ x) j.1 * (liftInt N *ᵥ u) j.2 := by
      simp only [mulVec,dotProduct,Fintype.sum_prod_type,sum_mul,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro k _
      simp only [pairLine,pairOp,liftInt,map_apply,of_apply,map_mul]
      ring
    _ = _ := by rw [w,r]; simp only [Pi.smul_apply,smul_eq_mul,pairLine]; ring

theorem Rep.conjugate (p : Rep x a m) : Rep (star x) (star a) m := by
  obtain ⟨M,h,w⟩ := p
  refine ⟨M,h,?_⟩
  funext i
  have j := congrArg star (congrFun w i)
  simp only [mulVec,dotProduct,star_sum,star_mul,Pi.smul_apply,smul_eq_mul,liftInt,
    map_apply,Int.coe_castRingHom,star_intCast,Pi.star_apply] at j ⊢
  simpa only [mul_comm] using j

theorem Rep.normSquare (p : Rep x a m) :
    Rep (pairLine (star x) x) ((‖a‖^2 : ℝ) : ℂ) (m*m) := by
  rw [Complex.ofReal_pow,← Complex.conj_mul']
  exact p.conjugate.tensor p

theorem Rep.distance (p : Rep x a m) (q : Rep u b m) :
    Rep (pairLine (pairLine (star x) x) (pairLine (star u) u))
      ((‖a‖^2-‖b‖^2 : ℝ) : ℂ) (m*m+m*m) := by
  have v := (p.normSquare.tensor (Rep.one (pairLine (star u) u))).sub
    ((Rep.one (pairLine (star x) x)).tensor q.normSquare)
  simpa only [one_mul,mul_one,Complex.ofReal_sub] using v

end WilliamsSSE.Paper.Orbit
end
