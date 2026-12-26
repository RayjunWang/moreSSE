import Paper.ExplicitScan

/-! # Reconstruction on the input stack and transfer of control -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Machine.Bit.Explicit
open Polynomial
open ShortLag (digits)
variable {R : Type} {k n m i j s t T x y a b c d h z : ℕ} {P : Polynomial ℕ}
  {M : Device R k} {u v : Point R k}

theorem push_back (p : Read x n c y) (h : n < T) (b : y ≠ 0) :
    (device M T a).step (front k (.undo (idx T (top (oddBit y) c))) (y/2)) =
      some (front k (.undo (idx T c)) y) := by
  have v : 0 < c := lt_of_lt_of_le (by positivity) p.bounds.1
  have e : ¬ top (oddBit y) c ≤ 1 := by unfold top; omega
  simp only [Device.step,device,front,idx_val (p.take b) (show n+1 ≤ T from h),
    if_neg e,Gate.step,first,set,(undo ..).1,(undo ..).2,split]

theorem restore_path (p : Read x n c y) (h : n ≤ T) (g : x ≤ m) :
    Track (device M T a) m (n+1) (front k (.undo (idx T c)) y)
      (lifted T (M.start x)) := by
  induction p with
  | start =>
    have e : (idx T 1).val = 1 := idx_val (Read.start (x:=x)) h
    refine .cons (fit g _) ?_ (.nil (fit g (.machine M.entry)))
    simp only [Device.step,device,front,e,le_refl,↓reduceIte,Gate.step]
    rfl
  | @take n c y p b ih =>
    exact .cons (fit ((p.take b).small.trans g) _) (push_back p h b) (ih (by omega))

theorem resume (p : Read x T c y) (g : x ≤ m) :
    Track (device M T a) m (4*T+2) ((device M T a).start x) (lifted T (M.start x)) := by
  have v : Track (device M T a) m (T+2) (front k (.scan (idx T c)) y)
      (lifted T (M.start x)) := by
    refine .cons (fit (p.small.trans g) _) ?_ (restore_path p le_rfl g)
    simp only [Device.step,device,front,idx_val p le_rfl,if_neg (not_lt.mpr p.bounds.1),Gate.step]
  rw [show 4*T+2 = (T+2) + 3*T by omega]
  exact (read_path p le_rfl g).join v

end WilliamsSSE.Paper.Machine.Bit.Explicit
end
