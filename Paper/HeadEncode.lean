import Paper.HeadTape

/-! # Encoding a natural number with the head at the low digit -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Machine.Bit.Tapes
open Polynomial
open ShortLag (digits)
open Explicit (oddBit)
variable {R Q : Type} {k n m i j s t T x y a b c d h z : ℕ} {P : Polynomial ℕ}
  {M : Device R k} {u v : Point R k}

def tag (x : ℕ) : Symbol :=
  if x = 0 then .blank else if x = 1 then .bottom else .digit (oddBit x)

def enc (x : ℕ) : Tape :=
  if x = 0 then origin else addCell (enc (x/2)) (tag x)
termination_by x
decreasing_by omega

theorem enc_empty : enc 0 = origin := by rw [enc, if_pos rfl]

theorem enc_add (h : x ≠ 0) : enc x = addCell (enc (x/2)) (tag x) := by
  rw [enc,if_neg h]

theorem enc_clear (x : ℕ) : Clear (enc x) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases q : x=0
    · rw [q,enc_empty]; exact fun _ _ => rfl
    rw [enc_add q]
    exact (ih _ (by omega)).install _

theorem enc_read (x : ℕ) : (enc x).read = tag x := by
  by_cases q : x=0
  · rw [q,enc_empty]; rfl
  rw [enc_add q,add_read]

theorem enc_pop (p : x ≠ 0) : (enc x).step .blank .left = enc (x/2) := by
  rw [enc_add p,(enc_clear _).erase]

theorem push_tag (u : Bool) (x : ℕ) :
    tag (top u x) =
      if tag x = .blank then (if u then .bottom else .blank) else .digit u := by
  have e : tag x = .blank ↔ x = 0 := by simp [tag]; split_ifs <;> simp_all
  rw [if_congr e rfl rfl]
  by_cases a : x = 0
  · subst x; cases u <;> rfl
  have b : 1 < top u x := by unfold top;omega
  rw [tag,if_neg (by omega : top u x ≠ 0),if_neg b.ne', (Explicit.undo u x).1,if_neg a]

end WilliamsSSE.Paper.Machine.Bit.Tapes
end
