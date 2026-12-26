import Paper.InnerBit

/-! # Finite inner product lemma with explicit loss -/
set_option autoImplicit false
noncomputable section
namespace SSEID.Hill
open Game Binding Finset
open scoped Classical
variable {X Y U V J : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V] [Fintype J]
   {m n k d t : ℕ}
open scoped BigOperators

def score (p : Vec n → B) (x : Vec n) : ℚ :=
  avg (fun r => hit (p r = inner x r))

def sumVote (p : Vec n → B) (x : Vec n) (s : Table n k) (j : Fin n) : ℚ :=
  avg (fun z => hit (view p s (truth x s) j z = x j))

theorem vote_bound (p : Vec n → B) (x : Vec n) (k : ℕ) (j : Fin n) :
    avg (fun s : Table n k => (sumVote p x s j - score p x)^2) ≤ 1 / (2:ℚ)^k := by
  let f := fun r => hit (p (r+basis j) = inner x (r+basis j))
  have t : test f := fun r => hit_bounds _
  have h : avg f = score p x := avg_shift (basis j) (fun r => hit (p r = inner x r))
  have b := sample_bound f t k
  rw [h] at b
  simpa only [sumVote,view_correct,f] using b

def risk (p : Vec n → B) (x : Vec n) (s : Table n k) :=
  ∑ j, (sumVote p x s j - score p x)^2

theorem risk_le (p : Vec n → B) (x : Vec n) (k : ℕ) :
    avg (risk (k:=k) p x) ≤ n / (2:ℚ)^k := by
  unfold risk
  rw [avg_sum]
  have a := Finset.sum_le_sum (s:=univ) (fun j _ => vote_bound p x k j)
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one_div] using a

theorem correct_mass (p : Vec n → B) (x : Vec n) {ε : ℚ} (a : 0 < ε)
    (b : 1/2 + ε ≤ score p x) (c : (2:ℚ)*n ≤ 2^k*ε^2) :
    1/2 ≤ avg (fun s : Table n k => hit (vote p s (truth x s) = x)) := by
  have bound (s : Table n k) : ε^2 * (1 - hit (vote p s (truth x s) = x)) ≤ risk p x s := by
    by_cases h : vote p s (truth x s) = x
    · rw [hit_pos h,sub_self,mul_zero]
      exact sum_nonneg (fun _ _ => sq_nonneg _)
    obtain ⟨j,r⟩ := Function.ne_iff.mp h
    have y : sumVote p x s j ≤ 1/2 := le_of_not_gt fun he => r (majority_ok _ _ he)
    rw [hit_neg h,sub_zero,mul_one]
    have z : ε^2 ≤ (sumVote p x s j - score p x)^2 := by
      rw [← neg_sq (sumVote p x s j - score p x),neg_sub]
      exact pow_le_pow_left₀ a.le (by linarith) _
    exact z.trans (single_le_sum (f:=fun j => (sumVote p x s j - score p x)^2)
      (fun _ _ => sq_nonneg _) (mem_univ j))
  have r := (avg_le bound).trans (risk_le p x k)
  rw [avg_mul,avg_sub,avg_const] at r
  have z : (n:ℚ) / 2^k ≤ ε^2 / 2 := (div_le_iff₀ (by positivity : (0:ℚ)<2^k)).mpr
    (by linarith)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ε^2)
  linarith

theorem goldreich_levin (p : Vec n → B) (x : Vec n) {ε : ℚ} (a : 0 < ε)
    (b : 1/2 + ε ≤ score p x) (c : (2:ℚ)*n ≤ 2^k*ε^2) :
    1 / (4*(2:ℚ)^k) ≤ avg (fun s : Table n k => avg (fun z : Guess k =>
      hit (vote p s z = x))) := by
  have g (s : Table n k) :
      hit (vote p s (truth x s) = x) / Fintype.card (Guess k) ≤
        avg (fun z : Guess k => hit (vote p s z = x)) := by
    rw [← avg_weight (fun z : Guess k => hit (vote p s z = x)) (truth x s)]
    exact avg_le fun z => mul_le_of_le_one_left (hit_bounds _).1 (hit_bounds _).2
  apply le_trans _ (avg_le g)
  simp only [div_eq_mul_inv,right_avg,Guess,Fintype.card_prod,ZMod.card,vec_card,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have t := correct_mass p x a b c
  have w := mul_le_mul_of_nonneg_right t (by positivity : 0 ≤ ((2:ℚ)*2^k)⁻¹)
  apply le_trans _ w
  apply le_of_eq
  rw [show (4:ℚ)*2^k=2*(2*2^k) by ring,mul_inv]
  ring

end SSEID.Hill
end
