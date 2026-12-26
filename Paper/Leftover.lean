import Paper.HashVariance

/-! # A finite leftover hash inequality with a public Toeplitz seed -/
set_option autoImplicit false
noncomputable section
namespace SSEID.Hill
open Game Binding Finset
open scoped Classical
variable {X Y U V J : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V] [Fintype J]
   {m n k d t : ℕ}
variable [Nonempty X]

theorem bad_mass (g : X → Prop) (v : X → Vec k) (T : Vec k → ℚ) (t : test T) :
    |avg (fun x => T (v x)) - avg T| ≤
      |∑ y, distance g v y * T y| + mass (fun x => ¬ g x) := by
  rw [← distance_test]
  have e : avg (fun x => T (v x)) - avg T =
      (avg (fun x => hit (g x) * T (v x)) - mass g * avg T) +
        avg (fun x => hit (¬g x) * (T (v x) - avg T)) := by
    unfold mass
    rw [← right_avg,← avg_sub,← avg_add,← avg_const (A:=X) (avg T)]
    simp only [avg_const]
    conv => lhs;rhs;rw [← avg_const (A:=X) (avg T)]
    rw [← avg_sub]
    apply avg_congr
    intro x
    by_cases h : g x <;> simp [hit,h]
  rw [e]
  apply (abs_add_le _ _).trans
  apply add_le_add le_rfl
  apply (avg_abs_le _).trans
  apply avg_le
  intro x
  rw [abs_mul,abs_of_nonneg (hit_bounds _).1]
  have h : |T (v x) - avg T| ≤ 1 := by
    have a := avg_range t
    have b := t (v x)
    rw [abs_le]
    constructor <;> linarith
  exact mul_le_of_le_one_right (hit_bounds _).1 h

theorem test_with_mask (g : X → Prop) (v : X → Vec k) (T : Vec k → ℚ) (t : test T)
    {r : ℚ} (a : 0 < r) :
    |avg (fun x => T (v x)) - avg T| ≤
      (r * (∑ y, distance g v y ^ 2) + 2^k * (1 / r)) + mass (fun x => ¬g x) := by
  refine (bad_mass g v T t).trans (add_le_add ?_ le_rfl)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have h := sum_le_sum (s:=univ) fun y _ => scalar_loss r a (distance g v y) (T y) (t y)
  simpa only [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,vec_card,
    Nat.cast_pow,Nat.cast_ofNat] using h

theorem leftover (g : X → Prop) (v : X → Vec n) (s : ℕ)
    (a : ∀ x, g x → Atom v x ≤ 1/(2:ℚ)^(k+2*s))
    (T : Mask n k → Vec k → ℚ) (t : ∀ D, test (T D)) :
    |avg (fun D => avg (fun x => T D (toe D (v x)))) - avg (fun D => avg (T D))| ≤
      2 / 2^s + mass (fun x => ¬g x) := by
  rw [← avg_sub]
  apply (avg_abs_le _).trans
  let r := (2:ℚ)^(k+s)
  have h := avg_le fun D => test_with_mask g (fun x => toe D (v x)) (T D) (t D)
    (by unfold r; positivity : 0 < r)
  simp only [avg_add,avg_mul,avg_const] at h
  apply h.trans
  apply add_le_add _ le_rfl
  have p := mul_le_mul_of_nonneg_left (variance_le g v k (by positivity) a)
    (by unfold r; positivity : 0 ≤ r)
  refine le_trans (add_le_add p le_rfl) (le_of_eq ?_)
  unfold r
  rw [pow_add,pow_add,two_mul,pow_add]
  field_simp
  ring

theorem no_loss (v : X → Vec n) (s : ℕ)
    (a : ∀ x, Atom v x ≤ 1/(2:ℚ)^(k+2*s))
    (T : Mask n k → Vec k → ℚ) (t : ∀ D, test (T D)) :
    |avg (fun D => avg (fun x => T D (toe D (v x)))) - avg (fun D => avg (T D))| ≤
      2 / 2^s := by
  simpa [mass,hit,avg_const] using leftover (fun _ : X => True) v s (fun x _ => a x) T t

end SSEID.Hill
end
