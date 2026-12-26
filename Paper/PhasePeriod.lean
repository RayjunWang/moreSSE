import Paper.PhaseTest

/-! # A quadratic cutoff for finding the period at a recurrent vertex -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PhaseOrder
open Matrix Williams Williams.Components
variable {I : Type} [Fintype I] [DecidableEq I]
  {A : Matrix I I ℕ} {x y : I} {n m d L p q g : ℕ}

theorem small_return (r : Recurrent A) (x : I) :
    ∃ n : ℕ, 0<n ∧ n ≤ Fintype.card I ∧ (A^n) x x ≠ 0 := by
  obtain ⟨n,h,t⟩ := r x
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  obtain ⟨y,a,b⟩ := path_split (m:=k) (n:=1) t
  obtain ⟨i,u,v⟩ := shorten a
  exact ⟨i+1,Nat.succ_pos _,u,path_join v b⟩

def dividesAt (A : Matrix I I ℕ) (x : I) (d : ℕ) :=
  ∀ i < Fintype.card I * Fintype.card I + 1, (A^i) x x ≠ 0 → d ∣ i

open scoped Classical in
def period (A : Matrix I I ℕ) (x : I) :=
  ((Finset.range (Fintype.card I+1)).filter (dividesAt A x)).sup id

theorem divides_all (r : Recurrent A) (u : dividesAt A x d)
    (e : (A^n) x x ≠ 0) : d ∣ n := by
  obtain ⟨l,w,b,h⟩ := small_return r x
  have h₀ : d ∣ l := u l (Nat.lt_succ_of_le
    (b.trans (Nat.le_mul_of_pos_left _ (w.trans_le b)))) h
  obtain ⟨m,z,t,v⟩ := residue_short w e
  have j := z.trans_le (Nat.mul_le_mul_right _ b)
  exact ((show Nat.ModEq l m n from t).dvd_iff h₀).mp (u m (by omega) v)

theorem period_eq (r : Recurrent A) (a : 0<p) (b : Gap A x p)
    (c : ∀ i, (A^i) x x ≠ 0 → p ∣ i) : period A x = p := by
  classical
  obtain ⟨l,t,u,e⟩ := small_return r x
  have h := (Nat.le_of_dvd t (c l e)).trans u
  unfold period
  apply le_antisymm
  · apply Finset.sup_le
    intro d k
    obtain ⟨i,s,v⟩ := b
    have m := (Finset.mem_filter.mp k).2
    exact Nat.le_of_dvd a ((Nat.dvd_add_iff_right (divides_all r m s)).mpr (divides_all r m v))
  exact Finset.le_sup (f:=id) (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h),fun i _ => c i⟩)

theorem period_spec (r : Recurrent A) (x : I) :
    0 < period A x ∧ Gap A x (period A x) ∧
    ∀ i, (A^i) x x ≠ 0 → period A x ∣ i := by
  obtain ⟨p,a,b,c⟩ := least_gap r x
  rw [period_eq r a b c]
  exact ⟨a,b,c⟩

end WilliamsSSE.Paper.PhaseOrder
end
