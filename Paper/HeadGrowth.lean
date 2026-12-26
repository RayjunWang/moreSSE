import Paper.HeadStart
import Paper.TapeOutput

/-! # A time bound controls the height of every binary stack -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine.Bit.Tapes
open ShortLag (digits)
variable {R : Type} {k m n t x : ℕ} {M : Device R k} {u v : Point R k}

theorem step_height (h : Within (2^n-1) u) (e : M.step u = some v) :
    Within (2^(n+1)-1) v := by
  have a (i) : u.2 i < 2^n :=
    Nat.lt_of_le_of_lt (h i) (Nat.sub_lt (by positivity) (by decide))
  rw [pow_succ]
  intro i
  have z := a i
  unfold Device.step at e
  generalize M.gate u.1 = g at e
  cases g with
  | halt => contradiction
  | go q =>
    obtain rfl := Option.some.inj e
    exact Nat.le_sub_one_of_lt (by dsimp; omega)
  | branch j b q r =>
    obtain rfl := Option.some.inj e
    exact Nat.le_sub_one_of_lt (by dsimp; omega)
  | push j b q =>
    obtain rfl := Option.some.inj e
    change Function.update u.2 j (top b (u.2 j)) i ≤ _
    by_cases hij : i = j
    · subst i
      rw [Function.update_self,top]
      have := a j
      cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
    rw [Function.update_of_ne hij]
    omega
  | pop j q =>
    obtain rfl := Option.some.inj e
    change Function.update u.2 j (u.2 j/2) i ≤ _
    by_cases hij : i = j
    · subst i
      rw [Function.update_self]
      have := a j
      omega
    rw [Function.update_of_ne hij]
    omega

theorem track_height (r : Track M m t u v) (h : Within (2^n-1) u) :
    Track M (2^(n+t)-1) t u v := by
  induction r generalizing n with
  | nil _ => exact .nil h
  | @cons a b c d _ e _ ih =>
    refine .cons (fun i => (h i).trans ?_) e ?_
    · exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (by omega)) _
    rw [show n+(d+1)=n+1+d by omega]
    exact ih (step_height h e)

theorem input_height (M : Device R k) (x : ℕ) :
    Within (2^(stream x).length-1) (M.start x) := by
  have e := Nat.le_sub_one_of_lt (height_bounds x).1
  rw [← (stream_word x).2] at e
  intro i
  change bank k [x] i ≤ _
  by_cases h : i.val = 0
  · simpa [bank,get,h] using e
  simp [bank,get,h]

end WilliamsSSE.Paper.Machine.Bit.Tapes
end
