import SSEID
import Binding
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.GCongr

/-!
# Parameters for Section 22

The parameter `lam` is the positive integer in the paper. Widths count bits.
The offset `h` implements the convention `Fin (h + 1)` of the residual gates.
-/

set_option autoImplicit false

namespace SSEID

structure Params where
  lam : ℕ
  pos : 0 < lam

namespace Params

variable (p : Params)

def d := 2 * p.lam + 2
def steps := 2 * p.lam
def h := p.steps - 1
def b := 7 * p.lam + 3
def scale : ℕ := 2 ^ (3 * p.lam)
def g := p.lam + Nat.clog 2 (2 * p.d * (p.d - 1))
def m := p.lam * (p.d ^ 2 + 2 * p.d) + 2 * p.lam * p.g
def endpointBits := 2 * p.b * p.d ^ 2
def threshold := p.m + p.endpointBits + 1

def w := 2 * p.b + Nat.clog 2 p.d
def n := 2 * p.steps * p.d ^ 2 * p.b
def q := p.n + (p.steps + 1) * p.d ^ 2
def viewBits := p.w * (p.n + p.q)
def tau := p.lam + 1
def k := p.viewBits + 3 * p.tau
def rounds := 3 * p.tau

def proverCoins := p.w * (2 * p.n + 3 * p.q) + 3 * p.tau
def sessionBits :=
  p.k + p.viewBits - 1 + p.rounds * (3 * p.k + 3 * p.q * p.w + 2 + 2 * (p.viewBits + p.tau))

theorem d_ge : 4 ≤ p.d := by unfold d; have := p.pos; omega
theorem d_pos : 0 < p.d := by have := p.d_ge; omega
theorem steps_pos : 0 < p.steps := by unfold steps; have := p.pos; omega
theorem h_succ : p.h + 1 = p.steps := Nat.sub_add_cancel p.steps_pos
theorem b_pos : 0 < p.b := by unfold b; omega
theorem w_pos : 0 < p.w := by unfold w; have := p.b_pos; omega
theorem b_le_w : p.b ≤ p.w := by unfold w; omega
theorem n_pos : 0 < p.n := by
  have := p.steps_pos
  have := p.d_pos
  have := p.b_pos
  unfold n
  positivity

theorem view_pos : 0 < p.viewBits := by
  have := p.n_pos
  have := p.w_pos
  unfold viewBits
  positivity

theorem capacity : p.d * 2 ^ (2 * p.b) ≤ 2 ^ p.w := by
  rw [w, pow_add, mul_comm p.d]
  exact Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide : 1 < 2) _)

theorem move_capacity : 2 * p.d * (p.d - 1) ≤ 2 ^ p.g :=
  (Nat.le_pow_clog (by decide : 1 < 2) _).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))

theorem scale_pos : 0 < p.scale := by unfold scale; positivity

theorem entry_capacity :
    p.scale * (2 ^ (2 * p.lam + 1)) ^ 2 + p.scale < 2 ^ p.b := by
  have hl : 3 * p.lam < 7 * p.lam + 2 := by omega
  unfold scale b
  rw [← pow_mul, ← pow_add, show 3 * p.lam + (2 * p.lam + 1) * 2 =
    7 * p.lam + 2 by omega, pow_succ 2 (7 * p.lam + 2)]
  have hlt := Nat.pow_lt_pow_right (by decide : 1 < 2) hl
  omega

theorem challenge_error :
    (1 / 2 : ℚ) ^ p.tau + (3 / 4 : ℚ) ^ p.rounds < (1 / 2 : ℚ) ^ p.lam := by
  have ht : p.tau ≠ 0 := by unfold tau; omega
  have h : ((3 / 4 : ℚ) ^ 3) ^ p.tau < (1 / 2 : ℚ) ^ p.tau :=
    pow_lt_pow_left₀ (by norm_num) (by norm_num) ht
  rw [rounds, pow_mul]
  calc
    _ < (1 / 2 : ℚ) ^ p.tau + (1 / 2 : ℚ) ^ p.tau := add_lt_add_right h _
    _ = _ := by rw [tau, pow_succ]; ring

theorem sample_sizes :
    let a : Params := ⟨1, by decide⟩
    a.m = 36 ∧ a.n = 640 ∧ a.viewBits = 29216 ∧ a.sessionBits = 1207509 := by
  decide

end Params
end SSEID
