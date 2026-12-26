import Paper.HeadPair

/-! # Simulating an entire bounded computation -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Machine.Bit.Tapes
open Polynomial
open ShortLag (digits)
open Explicit (oddBit)
variable {R Q : Type} {k n m i j s t T x y a b c d h z : ℕ} {P : Polynomial ℕ}
  {M : Device R k} {u v : Point R k}

def runFrame (u : Point R k) := frame (some u.1) [] u.2

theorem advance (a : Within (2^n-1) u) (e : M.step u = some v)
    (b : Within (2^n-1) v) : Path (compile M) (n+1) 2 (runFrame u) (runFrame v) := by
  obtain ⟨p,r,h⟩ := action_correct (g:=M.gate u.1) (w:=u.2) (y:=v.1) (z':=v.2) e
    (stored_inside b)
  refine two (M:=M) (q:=some u.1) (r:=some v.1) (l:=[]) (read:=false)
    (stored_inside a) (stored_inside b) ?_ h
  exact congrArg some r

theorem advance_all (a : Track M (2^n-1) t u v) :
    Path (compile M) (n+1) (2*t) (runFrame u) (runFrame v) := by
  induction a with
  | nil h => exact .nil (stored_inside h)
  | @cons u y z t h e b ih =>
    rw [Nat.mul_succ,Nat.add_comm (2*t)]
    exact (advance h e b.left).join ih

def finalFrame (u : Point R k) : Frame (Control R k) k :=
  ⟨.halt (decide (u.2 0 = 0)),[],stored u.2⟩

theorem final_step (a : Within (2^n-1) v) (h : M.step v = none) :
    Path (compile M) (n+1) 1 (runFrame v) (finalFrame v) := by
  have e : M.gate v.1 = .halt := by
    unfold Device.step at h
    cases e : M.gate v.1 <;> simp_all only [Gate.step,reduceCtorEq]
  refine Path.one ?_ (stored_inside a) (stored_inside a)
  simp [Program.step,runFrame,frame,compile,e,action,visible,blank,
    Frame.execute,change,finalFrame]

end WilliamsSSE.Paper.Machine.Bit.Tapes
end
