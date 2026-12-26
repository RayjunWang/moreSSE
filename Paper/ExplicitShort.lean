import Paper.ExplicitScan

/-! # Short inputs end at a table entry with the required answer -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Machine.Bit.Explicit
open Polynomial
open ShortLag (digits)
variable {R : Type} {k n m i j s t T x y a b c d h z : ℕ} {P : Polynomial ℕ}
  {M : Device R k} {u v : Point R k}

theorem look (p : Read x n c 0) (h : n < T) :
    (device M T a).step (front k (.scan (idx T c)) 0) =
      some (front k (.look (idx T c)) 0) := by
  have e : c < 2^T := p.bounds.2.trans_le (Nat.pow_le_pow_right (by decide) h)
  have q : Peek.nonempty.eval 0 = false := by decide
  simp only [Device.step,device,front,idx_val p h.le,if_pos e,Gate.step,first,q,
    Bool.false_eq_true,↓reduceIte]

theorem verdict (i : Index T) (g : 1 ≤ m) :
    ∃ o, Track (device M T a) m 1 (front k (.look i) 0) o ∧
      (device M T a).step o = none ∧ (table M a i = true ↔ o.2 0 = 0) := by
  by_cases v : table M a i = true
  · refine ⟨front k .stop 0, .cons (fit (Nat.zero_le _) _) ?_ (.nil (fit (Nat.zero_le _) _)),
      rfl,⟨fun _ => rfl,fun _ => v⟩⟩
    simp only [Device.step,device,front,if_pos v,Gate.step]
  refine ⟨front k .stop 1, .cons (fit (Nat.zero_le _) _) ?_ (.nil (fit g _)),
    rfl,iff_of_false v (show (1:ℕ) ≠ 0 from one_ne_zero)⟩
  simp only [Device.step,device,front,if_neg v,Gate.step,first,set]
  rfl

theorem cached (p : Read x n c 0) (h : n < T) (g : x ≤ m) (j : 1 ≤ m)
    (w : Track M b t (M.start x) v) (e : M.step v = none) (l : t ≤ a) :
    ∃ o, Track (device M T a) m (3*n+2) ((device M T a).start x) o ∧
      (device M T a).step o = none ∧ (v.2 0 = 0 ↔ o.2 0 = 0) := by
  obtain ⟨o,q,y,u⟩ := verdict (M:=M) (a:=a) (idx T c) j
  have r := Track.cons (fit (Nat.zero_le m) _) (look p h) q
  rw [Nat.add_comm]
  exact ⟨o,(read_path p h.le g).join r,y,(table_eq p h.le w e l).symm.trans u⟩

end WilliamsSSE.Paper.Machine.Bit.Explicit
end
