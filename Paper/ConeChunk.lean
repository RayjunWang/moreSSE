import Paper.ConeWeight

/-! # Splitting any nonzero element of one kernel -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Cone
open Finset
open scoped Classical
variable {I J K : Type} [Fintype I] {n m b c k d : ℕ}
  {x y z : I → ℕ} {w : I → ℤ}

def Chunk (w : I → ℤ) (x : I → ℕ) (d : ℕ) :=
  ∃ y, y ≤ x ∧ y ≠ 0 ∧ value w y = 0 ∧ Limit y d

theorem small_pair (p : Bound w b) {i j : I} (a : 0 < w i) (g : w j < 0)
    (u : b ≤ x i) (v : b ≤ x j) (r : b ≤ d) : Chunk w x d := by
  let s := (-w j).toNat
  let t := (w i).toNat
  have as₀ := abs_le.mp (p j)
  have at₀ := abs_le.mp (p i)
  have ns : (s:ℤ) = -w j := Int.toNat_of_nonneg (by omega)
  have nt : (t:ℤ) = w i := Int.toNat_of_nonneg a.le
  have es : s ≤ b := by omega
  have et : t ≤ b := by omega
  have ne : i ≠ j := by intro h; subst i;omega
  refine ⟨unitAt i s + unitAt j t,?_,?_,?_,?_⟩
  · intro k
    by_cases h : i = k
    · subst k
      simpa [unitAt,Ne.symm ne] using es.trans u
    by_cases l : j = k
    · subst k
      simpa [unitAt,h] using et.trans v
    simp [unitAt,h,l]
  · intro h
    have z := congrFun h i
    simp [unitAt,Ne.symm ne] at z
    omega
  · rw [add_value,unit_value,unit_value,ns,nt]
    ring
  · intro k
    simp only [unitAt,Pi.add_apply]
    split_ifs with h l
    · exact (ne (h.trans l.symm)).elim
    all_goals omega

theorem positive_chunk (h : value w x = 0) (p : Bound w b) (q : Fintype.card I ≤ n)
    {i : I} (g : singleCap n b < x i) (u : 0 ≤ w i) : Chunk w x (singleCap n b) := by
  rcases u.eq_or_lt with z|a
  · unfold singleCap at *
    refine ⟨unitAt i 1,?_,?_,by rw [unit_value,← z,zero_mul],?_⟩
    · intro j
      by_cases f : i = j
      · subst j
        simpa only [unitAt,if_true] using (show 1 ≤ x i by omega)
      simp [unitAt,f]
    · intro e
      have f := congrFun e i
      simp [unitAt] at f
    · intro j
      unfold unitAt
      split <;> omega
  obtain ⟨j,s,t⟩ := balancing h p q g a
  unfold singleCap at *
  exact small_pair p a s (by omega) t.le (by omega)

theorem chunk (h : value w x = 0) (p : Bound w b) (q : Fintype.card I ≤ n)
    (ne : x ≠ 0) : Chunk w x (singleCap n b) := by
  by_cases z : Limit x (singleCap n b)
  · exact ⟨x,le_rfl,ne,h,z⟩
  unfold Limit at z
  push Not at z
  obtain ⟨i,g⟩ := z
  rcases le_total 0 (w i) with a|u
  · exact positive_chunk h p q g a
  have y := positive_chunk (w:=-w) (x:=x) (by rw [value_flip,h,neg_zero])
    (b:=b) (fun i => by simpa only [Pi.neg_apply,abs_neg] using p i) q g (neg_nonneg.mpr u)
  obtain ⟨s,t,v,e,l⟩ := y
  rw [value_flip,neg_eq_zero] at e
  exact ⟨s,t,v,e,l⟩

end WilliamsSSE.Paper.Cone
end
