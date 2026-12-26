import Paper.ProtectedSelect

/-! # Explicit logarithmic length and capacity -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Protected
open Williams Williams.Components Signed Periods Streams
open Matrix Function Finset
open Classical
variable {m n p d b k a i j r s w L u t : ℕ}
variable {A : Mat m m} {x y z : Seq m}
open Williams.Restriction.Windows (Same Repeats)
variable {F G : Finset (Seq m)} {N K e : ℕ}

def lg (K : ℕ) := Nat.log 2 (K+1) + 1
def budget (e B K : ℕ) := e+B+3+lg K+lg K+lg K
def length (e B p K : ℕ) := 4 * width p (budget e B K) + 1

theorem lg_pos (K : ℕ) : 0 < lg K := Nat.succ_pos _

theorem enough (e B K : ℕ) :
    K*K+K*(B+K*K) < 2^budget e B K ∧ B+K*K < 2^budget e B K := by
  have x := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (K+1)
  have y : e+B+3 < 2^(e+B+3) := Nat.lt_two_pow_self
  let u := 2 ^ lg K
  have h : K < u := by change K < 2^(Nat.log 2 (K+1)+1); omega
  have a : 1 ≤ u := by omega
  have v : u ≤ u*u := Nat.le_mul_of_pos_right _ a
  have w : u*u ≤ u*u*u := Nat.le_mul_of_pos_right _ a
  have b : K*K ≤ u*u := Nat.mul_le_mul h.le h.le
  have c : K*(K*K) ≤ u*u*u := le_trans (Nat.mul_le_mul h.le b) (by rw [mul_assoc])
  have r : K*B ≤ B*(u*u*u) := by rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have z : B ≤ B*(u*u*u) := Nat.le_mul_of_pos_right _ (by omega)
  have s := Nat.mul_le_mul_right (u*u*u) (show B+3 ≤ 2^(e+B+3) by omega)
  have f : 2^budget e B K = 2^(e+B+3)*(u*u*u) := by
    unfold budget u
    rw [pow_add,pow_add,pow_add]; ring
  rw [f,mul_add K B]
  rw [add_mul,show 3*(u*u*u)=u*u*u+u*u*u+u*u*u by ring] at s
  omega

theorem mark_room (hp : 0 < p) (e B K : ℕ) : e+e ≤ 4*width p (budget e B K) := by
  have a := Nat.le_mul_of_pos_right (budget e B K+3) hp
  unfold width budget at *
  omega

theorem logarithmic (e B p K : ℕ) :
    length e B p K ≤ (4*(e+B+9)*p+1)*lg K := by
  have a := Nat.le_mul_of_pos_right (e+B+6) (lg_pos K)
  have g : budget e B K + 3 ≤ (e+B+9)*lg K := by
    unfold budget
    nlinarith
  have b := Nat.mul_le_mul_right p g
  unfold length width
  nlinarith [lg_pos K]

end WilliamsSSE.Paper.Protected
end
