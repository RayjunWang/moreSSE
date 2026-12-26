import Paper.HeadSpace

/-! # Binary input in high-to-low order -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Machine.Bit.Tapes
open Polynomial
open ShortLag (digits)
open Explicit (oddBit)
variable {R Q : Type} {k n m i j s t T x y a b c d h z : ℕ} {P : Polynomial ℕ}
  {M : Device R k} {u v : Point R k}

def stream (x : ℕ) : List Bool :=
  if x = 0 then [] else stream (x/2) ++ [oddBit x]
termination_by x
decreasing_by omega

def evalBits (v : List Bool) := v.foldl (fun x b => top b x) 0

theorem stream_word (x : ℕ) :
    evalBits (stream x) = x ∧ (stream x).length = (enc x).pos := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases h : x=0
    · subst x; rw [stream,if_pos rfl,enc_empty]; exact ⟨rfl,rfl⟩
    obtain ⟨a,b⟩ := ih (x/2) (by omega)
    rw [stream,if_neg h,enc_add h,List.length_append,b]
    refine ⟨?_,rfl⟩
    rw [evalBits,List.foldl_append]
    change top (oddBit x) (evalBits (stream (x/2))) = x
    rw [a,Explicit.split]

theorem stream_length (e : x ≠ 0) : (stream x).length = digits x :=
  (stream_word x).2.trans (exact_pos e)

theorem stream_injective : Function.Injective stream :=
  Function.LeftInverse.injective (g:=evalBits) (fun x => (stream_word x).1)

end WilliamsSSE.Paper.Machine.Bit.Tapes
end
