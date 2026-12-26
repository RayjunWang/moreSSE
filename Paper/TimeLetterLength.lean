import Paper.TimeSignedLength

/-! # Lower bounds with unary dimensions for empty interfaces -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast.Length
open Matrix Williams.PositiveDelay
open Machine.Binary
open ShortLag (digits)
open Finset
variable {m n k l : ℕ}

open Route

theorem letter_low (s : Letter) : s.size ≤ 4*digits s.code := by
  let d := Nat.pair (2^s.rows) (2^s.cols)
  let t := Nat.pair (buffer s.S) s.back.toNat
  let w := Nat.pair (buffer s.R) t
  have i : digits (2^s.rows) ≤ digits s.code :=
    (pair_left _ (2^s.cols)).trans (pair_left d w)
  have j : digits (2^s.cols) ≤ digits s.code :=
    (pair_right (2^s.rows) _).trans (pair_left d w)
  have x : matrixSize s.R ≤ digits s.code :=
    (matrix_low s.R).trans ((pair_left _ t).trans (pair_right d w))
  have y : matrixSize s.S ≤ digits s.code :=
    (matrix_low s.S).trans ((pair_left _ s.back.toNat).trans
      ((pair_right (buffer s.R) t).trans (pair_right d w)))
  rw [digits_unary] at i j
  unfold Letter.size
  omega

theorem stream_low (w : Fin k → Letter) :
    ∑ i, (w i).size ≤ 4 * digits (encode (fun i => (w i).code) 0) := by
  have h := sum_le_sum (s:=univ) (fun i _ => letter_low (w i))
  rw [← Finset.mul_sum] at h
  exact h.trans (Nat.mul_le_mul_left _ (list_low _))

theorem endpoints (A B : WilliamsSSE.Square) :
    ShortLag.size A + ShortLag.size B ≤ digits (write A (write B 1)) := by
  apply exp_low
  have t := (write_bounds B 1).1
  rw [mul_one] at t
  rw [pow_add]
  exact (Nat.mul_le_mul_left _ t).trans ((write_bounds ..).1.trans (Nat.le_succ _))

theorem packet_low (z : Packet) : z.size ≤ 7*digits z.code := by
  let a := write z.A (write z.B 1)
  let b := Nat.pair (2^z.level) (2^z.len)
  let c := encode (fun i => (z.item i).code) 0
  have x : ShortLag.size z.A + ShortLag.size z.B ≤ digits z.code :=
    (endpoints z.A z.B).trans (pair_left a (Nat.pair b c))
  have y : digits b ≤ digits z.code :=
    (pair_left b c).trans (pair_right a (Nat.pair b c))
  have l := (pair_left (2^z.level) (2^z.len)).trans y
  have n := (pair_right (2^z.level) (2^z.len)).trans y
  rw [digits_unary] at l n
  have u : digits c ≤ digits z.code :=
    (pair_right b c).trans (pair_right a (Nat.pair b c))
  have w := (stream_low z.item).trans (Nat.mul_le_mul_left _ u)
  unfold Packet.size
  omega

end WilliamsSSE.Paper.Fast.Length
end
