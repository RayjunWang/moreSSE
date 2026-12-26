import Paper.GenerationCost

/-! # A fixed polynomial scale and the appropriate prefix at every length -/
set_option autoImplicit false
noncomputable section
namespace SSEID.Hill
open Game Binding Circuit Rates Finset
open scoped Classical
variable {X Y Z J : Type} {m n k d a b c : ℕ} {S : Code X}
open Filter

theorem grows (n : ℕ) : n < budgetLen n := by
  have h := Nat.le_self_pow (by decide : 7 ≠ 0) (n+3)
  unfold budgetLen
  omega

theorem increasing : StrictMono budgetLen := by
  intro i j h
  apply Nat.mul_lt_mul_of_pos_left _ (by decide : 0 < 4096)
  exact Nat.pow_lt_pow_left (by omega) (by decide)

def index (m : ℕ) : ℕ := Nat.find (show ∃ n, m < budgetLen (n+1) from
  ⟨m,lt_trans (Nat.lt_succ_self m) (grows _)⟩)

theorem upper (m : ℕ) : m < budgetLen (index m+1) := by
  unfold index
  exact Nat.find_spec (show ∃ i, m < budgetLen (i+1) from
    ⟨m,lt_trans (Nat.lt_succ_self m) (grows _)⟩)

theorem index_le (m : ℕ) : index m ≤ m :=
  Nat.find_min' _ (lt_trans (Nat.lt_succ_self m) (grows _))

theorem lower (h : budgetLen 0 ≤ m) : budgetLen (index m) ≤ m := by
  by_cases p : index m = 0
  · rwa [p]
  have u : ¬ m < budgetLen ((index m-1)+1) :=
    Nat.find_min (show ∃ n, m < budgetLen (n+1) from
      ⟨m,lt_trans (Nat.lt_succ_self m) (grows _)⟩) (show index m-1 < index m by omega)
  rwa [Nat.sub_add_cancel (by omega),not_lt] at u

def interval (n : ℕ) := Finset.Ico (budgetLen n) (budgetLen (n+1))

theorem start_mem (n : ℕ) : budgetLen n ∈ interval n :=
  mem_Ico.mpr ⟨le_rfl,increasing (Nat.lt_succ_self _)⟩

theorem member (h : budgetLen 0 ≤ m) : m ∈ interval (index m) :=
  mem_Ico.mpr ⟨lower h,upper m⟩

theorem selects (p : m ∈ interval n) : index m = n := by
  obtain ⟨a,b⟩ := mem_Ico.mp p
  have h : n < index m+1 := increasing.lt_iff_lt.mp (a.trans_lt (upper m))
  have j : index m < n+1 := increasing.lt_iff_lt.mp
    ((lower ((increasing.monotone (Nat.zero_le _)).trans a)).trans_lt b)
  omega

theorem limit_index : Tendsto index atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (budgetLen b)] with m h
  have := increasing.lt_iff_lt.mp (h.trans_lt (upper m))
  omega

theorem poly_next : Poly (fun n => budgetLen (n+1)) :=
  (poly_const 4096).mul (((poly_offset 1).add (poly_const 3)).pow 7)

end SSEID.Hill
end
