import Paper.ExactLength

/-! # The coefficient at each of the extra vertices -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Words.Long
open Williams Williams.Components Williams.PositiveDelay Matrix Finset
open scoped Classical
variable {a h k t l : ℕ}


theorem suffix_at (c : ℕ) (u : Fin t → ℕ)
    (h : ∀ i, u i = c + ∑ j, if i < j then u j else 0) (i : Fin t) :
    u i = 2^(t-(i.val+1))*c := by
  induction t with
  | zero => exact Fin.elim0 i
  | succ t ih =>
    have hs (v : Fin t) : u v.succ = c + ∑ j, if v < j then u (Fin.succ j) else 0 := by
      simpa only [Fin.sum_univ_succ,Fin.not_lt_zero,if_false,zero_add,Fin.succ_lt_succ_iff]
        using h v.succ
    refine Fin.cases ?_ (fun j => ?_) i
    · have b := suffix_sum c (fun i => u i.succ) hs
      have a := h 0
      rw [Fin.sum_univ_succ] at a
      simp only [lt_self_iff_false,if_false,zero_add,Fin.succ_pos,if_true] at a
      simpa only [Fin.val_zero,zero_add,Nat.add_sub_cancel,add_comm c] using a.trans
        ((Nat.add_comm c _).trans b)
    · simpa only [Fin.val_succ,Nat.succ_sub_succ_eq_sub] using ih (fun i => u i.succ) hs j

theorem row_coefficients {U : Matrix (V t) (V 0) ℕ} (p : G t a h * U = U * base) :
    ∀ i : Fin t, U (extra i) z = 2^(t-(i.val+1)) * U z z := by
  apply suffix_at (U z z) (fun i => U (extra i) z)
  intro i
  have q := congrArg (fun M : Matrix (V t) (V 0) ℕ => M (extra i) z) p
  change (G t a h * U) (extra i) z = (U * base) (extra i) z at q
  rw [row_extra,col_z,(shape p).ey,zero_add] at q
  exact q.symm

end WilliamsSSE.Paper.Words.Long
end
