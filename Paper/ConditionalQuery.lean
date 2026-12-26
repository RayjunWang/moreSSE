import Paper.BitSlot

/-! # Comparison with the single conditional-bit experiment -/
set_option autoImplicit false
noncomputable section
namespace SSEID.Hill
open Game Binding Finset
open scoped Classical
variable {X Y U V J : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V] [Fintype J]
   {m n k d t : ℕ}
variable (f : Vec n → Vec n)
open Function

theorem plug (i : Stage n) (j : Ix n) (z : Tape f) (w : Draw n)
    (c : ℕ) (a : j.val ≤ c) (b : c ≤ j.val+1) :
    atBit f i c (putBit f i j z w) =
      injectBit f z i j (f w.1) (history f z i j w.1) w.2.1
        (if j.val < c then ideal f i w.1 (inner w.1 w.2.1) w.2.2 else inner w.1 w.2.1) := by
  rw [atBit,gate_bit f i j z w _ a b]
  simp only [chunk,injectBit,putBit,head,firstRaw,input_update]
  congr 2
  funext l
  by_cases h : l.val < i.val
  · have e : l ≠ i := fun p => h.ne (congrArg Fin.val p)
    simp only [if_pos h,dif_pos h,setRow,update_of_ne e,past_update,history]
    rfl
  simp only [if_neg h,dif_neg h]

theorem draw_gap (t : Public f → Bool) (z : Tape f) (i : Stage n) (j : Ix n) :
    avg (fun w => accept (t (atBit f i j.val (putBit f i j z w)))) -
      avg (fun w => accept (t (atBit f i (j.val+1) (putBit f i j z w)))) =
      eligible_gap f (history f z i j) (query f t z i j) := by
  rw [← avg_sub,avg_pair]
  apply avg_congr
  intro x
  rw [avg_pair]
  have h (w : Draw n) := plug f i j z w j.val le_rfl (Nat.le_succ _)
  have g (w : Draw n) := plug f i j z w _ (Nat.le_succ j.val) le_rfl
  simp only [h,g,lt_self_iff_false,if_false,Nat.lt_succ_self,if_true,ideal]
  by_cases a : eligible f i.val x
  · rw [hit_pos a,one_mul]
    simp only [if_pos a,advantage,query,avg_sub,avg_const]
  rw [hit_neg a,zero_mul]
  simp only [if_neg a,sub_self,avg_const]

theorem point_bound (t : Public f → Bool) (i : Stage n) (j : Ix n) :
    ∃ z : Tape f,
      |prob f t (atBit f i j.val) - prob f t (atBit f i (j.val+1))| ≤
        |eligible_gap f (history f z i j) (query f t z i j)| := by
  rw [prob,prob,refresh_bit f i j,
    refresh_bit f i j (fun z => accept (t (atBit f i (j.val+1) z))),← avg_sub]
  simp only [draw_gap]
  exact avg_exists_abs _

end SSEID.Hill
end
