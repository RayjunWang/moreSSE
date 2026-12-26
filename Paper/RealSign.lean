import Paper.PositivePower
import Paper.Dominance

/-! # Sign by a bounded power for rectangular intertwiners -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Oscillation
open Matrix Finset
variable {I J : Type} [Fintype I] [Fintype J]
  {P : Matrix I I ℝ} {Q : Matrix J J ℝ} {R : Matrix I J ℝ} {S : Matrix J I ℝ}
  {x w : I → ℝ} {u : J → ℝ} {r s d d' : ℝ} {K b q l : ℕ}

theorem multiplier (hw : ∑ i, w i = 1) (hu : ∀ i, 0 < u i) (su : ∑ i, u i = 1)
    (hs : ∀ i j, |S i j| ≤ 2^b) (h : u ᵥ* S = d' • w) :
    |d'| ≤ (Fintype.card I:ℝ)*2^b := by
  have z := scalar_size hu su (sum_size hs)
  rwa [dotProduct_mulVec,h,normalized hw] at z

theorem lower_mean [Nonempty I] (hw : ∑ i, w i = 1) (hu : ∀ i, 0 < u i) (su : ∑ i, u i = 1)
    (hs : ∀ i j, |S i j| ≤ 2^b) (h : u ᵥ* S = d' • w) (v : d*d' = r^l) (hr : 1 ≤ r) :
    ((Fintype.card I:ℝ)*2^b)⁻¹ ≤ |d| := by
  have c := multiplier hw hu su hs h
  rw [inv_le_iff_one_le_mul₀ (by positivity : (0:ℝ)< Fintype.card I * 2^b)]
  apply le_trans _ (mul_le_mul_of_nonneg_left c (abs_nonneg d))
  rw [← abs_mul,v]
  exact (one_le_pow₀ hr).trans (le_abs_self _)

structure Weight (P : Matrix I I ℝ) (w : I → ℝ) (r : ℝ) : Prop where
  pos : ∀ i, 0 < w i
  sum : ∑ i, w i = 1
  mul : w ᵥ* P = r • w
  rate : 1 ≤ r

theorem real_sign [DecidableEq I] [DecidableEq J] [Nonempty I] [Nonempty J]
    (p : ∀ i j, 0 ≤ P i j) (c : ∀ i j, 0 ≤ Q i j)
    (hp : Weight P w r) (hu : Weight Q u s)
    (hx : ∀ i, 0 < x i) (h : P *ᵥ x = r • x) (j : I)
    (hj : x j = 1) (le : ∀ i, x i ≤ 1)
    (lo : ∀ i k, 1 ≤ (P^q) i k) (hi : ∀ i k, (P^q) i k ≤ K)
    (pos : ∀ i k, 0 < (Q^q) i k)
    (a : P*R=R*Q) (t : Q*S=S*P) (f : R*S=P^l) (g : S*R=Q^l)
    (br : ∀ i k, |R i k| ≤ 2^b) (bs : ∀ i k, |S i k| ≤ 2^b) :
    r=s ∧ ∃ d d' : ℝ, w ᵥ* R = d • u ∧ u ᵥ* S = d' • w ∧ d*d' = r^l ∧
    ((Fintype.card I:ℝ)*2^b)⁻¹ ≤ |d| ∧
    ∀ i, 0 < d * ((P^(q * samples (Fintype.card I) K (Fintype.card J) b) * R) *ᵥ
        (fun _ => 1)) i := by
  have rp := zero_lt_one.trans_le hp.rate
  obtain ⟨e,d,d',m,n,z⟩ := common p c hp.mul hu.mul hp.pos hu.pos rp
    (zero_lt_one.trans_le hu.rate) a t f g (fun i k => zero_lt_one.trans_le (lo i k)) pos
  have v := lower_mean hp.sum hu.pos hu.sum bs n z hp.rate
  refine ⟨e,d,d',m,n,z,v,fun i => ?_⟩
  have y : Positive (P^q) x (r^q) j K := ⟨lo,hi,hx,hj,le,pow_pos rp _,power_right h q⟩
  have hmean : w ⬝ᵥ (R *ᵥ (fun _ => 1)) = d := by rw [dotProduct_mulVec,m,normalized hu.sum]
  have result := time_sign y hp.pos hp.sum (power_left hp.mul q) br (by rw [hmean]; exact v) i
  rw [hmean,mulVec_mulVec,← pow_mul] at result
  exact result

end WilliamsSSE.Paper.Oscillation
end
