import Paper.HeadGrowth

/-! # Reading every output digit in order from the first tape -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine.Bit.Tapes
open ShortLag (digits)
variable {R : Type} {k m n t x : ℕ} {M : Device R k} {u v : Point R k}

/-- The bottom marker denotes the leading one. No blank is needed
between the occupied cells. -/
def Tape.contents (v : Tape) : List Bool :=
  (List.range v.pos).map (fun j => bit (v.cells (j+1)))

theorem Tape.read_add (w : Tape) (s : Symbol) :
    (addCell w s).contents = w.contents ++ [bit s] := by
  simp only [Tape.contents,addCell,List.range_succ,List.map_append,
    List.map_cons,List.map_nil,Function.update_self]
  congr 1
  apply List.map_congr_left
  intro j hj
  rw [Function.update_of_ne (show j+1 ≠ w.pos+1 by
    have := List.mem_range.mp hj
    omega)]

theorem encoded_contents (x : ℕ) : (enc x).contents = stream x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases e : x = 0
    · subst x
      rw [enc_empty,stream,if_pos rfl]
      rfl
    rw [stream,if_neg e,enc_add e,Tape.read_add,ih (x/2) (by omega),bit_tag]

theorem output_digits (v : Point R k) :
    ((finalFrame v).work 0).contents = stream (v.2 0) :=
  encoded_contents _

theorem exact_run (r : Track M m t (M.start x) v) (h : M.step v = none) :
    let H := (stream x).length + t
    Path (compile M) (H+1) (2*(H+1)) ((compile M).start (stream x)) (finalFrame v) := by
  have a := track_height r (input_height M x)
  have b := start_work (M:=M) (x:=x) (a.left 0)
  have w := (b.join (advance_all a)).join (final_step a.right h)
  dsimp only
  rwa [show 2*((stream x).length+t+1) =
    2*(stream x).length+1+2*t+1 by omega]

end WilliamsSSE.Paper.Machine.Bit.Tapes
end
