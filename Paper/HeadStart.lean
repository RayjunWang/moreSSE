import Paper.HeadLoad

/-! # Starting with blank tapes and transferring control at the endmarker -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Machine.Bit.Tapes
open Polynomial
open ShortLag (digits)
open Explicit (oddBit)
variable {R Q : Type} {k n m i j s t T x y a b c d h z : ℕ} {P : Polynomial ℕ}
  {M : Device R k} {u v : Point R k}

theorem clean (k : ℕ) : stored (bank k [0]) = fun _ => origin := by
  funext i
  have e : bank k [0] i = 0 := by
    by_cases h : i.val = 0 <;> simp [bank,get,h]
  simp only [stored,e,enc_empty]

theorem start_work (p : x ≤ 2^n-1) :
    Path (compile M) (n+1) (2*(stream x).length+1)
      ((compile M).start (stream x)) (runFrame (M.start x)) := by
  have a := copy_stream (M:=M) p []
  rw [List.append_nil] at a
  have e : frame (R:=R) none (stream x) (bank k [0]) = (compile M).start (stream x) := by
    rw [frame,clean];rfl
  rw [e] at a
  exact a.join (Path.one rfl (copy_fits p) (copy_fits p))

theorem simulation (w : Track M (2^n-1) t (M.start x) v) (h : M.step v = none) :
    let D := compile M
    ∃ o, Path D (n+1) (2*((stream x).length+t+1)) (D.start (stream x)) o ∧
      D.step o = none ∧ (D.answer o.state = true ↔ v.2 0 = 0) := by
  have s := start_work (M:=M) (x:=x) (n:=n) (w.left 0)
  have r := (s.join (advance_all w)).join (final_step w.right h)
  refine ⟨finalFrame v,?_,rfl,decide_eq_true_iff⟩
  rwa [show 2*((stream x).length+t+1) = 2*(stream x).length+1+2*t+1 by omega]

end WilliamsSSE.Paper.Machine.Bit.Tapes
end
