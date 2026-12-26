import Paper.HeadPath
import Paper.ExplicitInput

/-! # The read-only binary input is copied using local transitions -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Machine.Bit.Tapes
open Polynomial
open ShortLag (digits)
open Explicit (oddBit)
variable {R Q : Type} {k n m i j s t T x y a b c d h z : ℕ} {P : Polynomial ℕ}
  {M : Device R k} {u v : Point R k}

theorem copy_fits (p : x ≤ 2^n-1) : Inside (n+1) (stored (bank k [x])) := by
  apply stored_inside
  intro i
  by_cases h : i=0
  · subst i; exact p
  have v : i.val ≠ 0 := fun a => h (Fin.ext a)
  simp [bank,get,v]

theorem copy_step (p : x ≤ 2^n-1) (l : List Bool) :
    Path (compile M) (n+1) 2 (frame none (oddBit x :: l) (bank k [x/2]))
      (frame none l (bank k [x])) := by
  have e : Function.update (bank k [x/2]) 0
      (top (oddBit x) (bank k [x/2] 0)) = bank k [x] := by
    rw [Explicit.first,Explicit.split,Explicit.set]
  have a := copy_fits (k:=k) p
  have b := push_works (w:=bank k [x/2]) (g:=oddBit x) (f:=0) (n:=n+1) (by rw [e];exact a)
  rw [e] at b
  exact two (M:=M) (q:=none) (r:=none) (l:=oddBit x :: l) (read:=true)
    (copy_fits (by omega : x/2 ≤ 2^n-1)) a rfl b

theorem copy_stream (p : x ≤ 2^n-1) (l : List Bool) :
    Path (compile M) (n+1) (2*(stream x).length)
      (frame none (stream x ++ l) (bank k [0])) (frame none l (bank k [x])) := by
  induction x using Nat.strong_induction_on generalizing l with
  | h x ih =>
    by_cases h : x=0
    · subst x
      rw [stream,if_pos rfl,List.nil_append]
      exact .nil (copy_fits p)
    rw [stream,if_neg h,List.length_append,List.length_singleton,
      Nat.mul_succ,List.append_assoc,List.singleton_append]
    exact (ih (x/2) (by omega) (by omega) _).join (copy_step p l)

end WilliamsSSE.Paper.Machine.Bit.Tapes
end
