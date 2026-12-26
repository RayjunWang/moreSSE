import Paper.OrderAut

/-! # Triangular generation of all the cyclic coordinates -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Stationary
open Williams Williams.Components Signed
variable {N j m : ℕ} {A : Mat m m}

def hit (A : Mat m m) (N : ℕ) (v : SG.Vector N) :=
  ∃ y : Actions A A, value N y = QuotientAddGroup.mk v

theorem hit_add {v w : SG.Vector N} (a : hit A N v) (b : hit A N w) :
    hit A N (v+w) := by
  obtain ⟨x,h⟩ := a
  obtain ⟨y,e⟩ := b
  exact ⟨compose x y,by rw [value_add,h,e,QuotientAddGroup.mk_add]⟩

theorem hit_zero (A : Mat m m) (N : ℕ) : hit A N 0 := by
  refine ⟨1,?_⟩
  have e := map_one (character A N)
  exact congrArg Multiplicative.toAdd e

theorem hit_mul {v : SG.Vector N} (a : hit A N v) (k : ℕ) : hit A N (k • v) := by
  induction k with
  | zero => rw [zero_smul]; exact hit_zero _ _
  | succ k ih => rw [succ_nsmul]; exact hit_add ih a

open scoped Fin.CommRing Fin.NatCast in
theorem hit_last (a : hit A (j+1) (SG.rotation (j+1) (j+1) 1))
    (v : Fin (j+1)) : hit A (j+1) (SG.rotation (j+1) (j+1) v) := by
  have w := hit_mul a v.val
  rw [← map_nsmul,nsmul_eq_mul,mul_one,Fin.cast_val_eq_self] at w
  exact w

theorem hit_raise {v : SG.Vector j} (a : hit A j v) (e : SG.group A j = ⊥) :
    ∃ w : SG.Vector (j+1), hit A (j+1) w ∧ SG.project (Nat.le_succ _) w = v := by
  obtain ⟨y,h⟩ := a
  obtain ⟨r,rfl⟩ := cases_action y
  let c := chosen (j+1) r
  refine ⟨c,⟨_,value_of_cost (x:=r) (chosen_spec _ r)⟩,?_⟩
  rw [value_of_cost (x:=r) (SG.restrict_cost (Nat.le_succ j) (chosen_spec _ r)),
    ← sub_eq_zero,← QuotientAddGroup.mk_sub,QuotientAddGroup.eq_zero_iff,e,
    AddSubgroup.mem_bot,sub_eq_zero] at h
  exact h

theorem last_only (v : SG.Vector (j+1)) (h : SG.project (Nat.le_succ j) v = 0) :
    v = SG.rotation (j+1) (j+1) (v (Fin.last j)) := by
  funext i
  by_cases e : i.val = j
  · rw [show i = Fin.last j by exact Fin.ext e]
    simp [SG.rotation,SG.transfer]
  have z : v i = 0 := congrFun h ⟨i.val,by omega⟩
  rw [z]
  simp [SG.rotation,Ne.symm e]

theorem triangular (empty : ∀ j ≤ N, SG.group A j = ⊥)
    (unit : ∀ j, 0 < j → j < N → hit A (j+1) (SG.rotation (j+1) (j+1) 1)) :
    ∀ v, hit A N v := by
  induction N with
  | zero =>
    intro v
    rw [show v = 0 by funext i; exact Fin.elim0 i]
    exact hit_zero _ _
  | succ n ih =>
    intro v
    obtain ⟨w,h,e⟩ := hit_raise (ih (fun j u => empty j (by omega))
      (fun j u l => unit j u (by omega)) (SG.project (Nat.le_succ n) v))
      (empty n (by omega))
    have t : hit A (n+1) (SG.rotation (n+1) (n+1) 1) := by
      by_cases z : n = 0
      · subst n
        rw [show (1 : Fin (0+1)) = 0 from rfl,map_zero]
        exact hit_zero _ _
      exact unit n (by omega) (by omega)
    have d := last_only (v-w) (by rw [map_sub,e,sub_self])
    have u := hit_add h (hit_last t ((v-w) (Fin.last n)))
    rwa [← d,add_sub_cancel] at u

end WilliamsSSE.Paper.Stationary
end
