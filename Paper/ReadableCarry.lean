import Paper.ReadableDigits

/-! # Column carries for an implicit sum -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
variable {i j : X → ℕ} {S : X → Prop} {u : X → ℕ → ℕ}
open Finset

variable {v : ℕ → ℕ} {r : ℕ}

def column (r : ℕ) (v : ℕ → ℕ) (i : ℕ) := ∑ j ∈ range r, digit (v j) i
def tails (r : ℕ) (v : ℕ → ℕ) (i : ℕ) := ∑ j ∈ range r, v j % 2^i
def carry (r : ℕ) (v : ℕ → ℕ) (i : ℕ) := tails r v i / 2^i

theorem tails_bound (r : ℕ) (v : ℕ → ℕ) (i : ℕ) : tails r v i ≤ r*2^i := by
  calc
    _ ≤ ∑ _j ∈ range r, 2^i := sum_le_sum fun j _ => (Nat.mod_lt _ (by simp : 0<2^i)).le
    _ = _ := by simp

theorem carry_bound (r : ℕ) (v : ℕ → ℕ) (i : ℕ) : carry r v i ≤ r :=
  (Nat.div_le_div_right (tails_bound r v i)).trans (Nat.mul_div_cancel r (by simp : 0<2^i)).le

theorem next_column (r : ℕ) (v : ℕ → ℕ) (i : ℕ) :
    tails r v (i+1)/2^i = carry r v i+column r v i := by
  simp only [tails,carry,column,residue_step,sum_add_distrib,← mul_sum]
  rw [Nat.add_mul_div_left _ _ (by simp)]

theorem next_carry (r : ℕ) (v : ℕ → ℕ) (i : ℕ) :
    carry r v (i+1) = (carry r v i+column r v i)/2 := by
  rw [← next_column, Nat.div_div_eq_div_mul]
  unfold carry
  rw [pow_succ]

theorem sum_digit (r : ℕ) (v : ℕ → ℕ) (i : ℕ) :
    digit (∑ j ∈ range r, v j) i = (carry r v i+column r v i)%2 := by
  rw [← next_column]
  change digit _ _ = digit (tails r v (i+1)) i
  have t : (∑ j ∈ range r, v j) = tails r v (i+1)+2^(i+1)*(∑ j ∈ range r, v j/2^(i+1)) := by
    rw [tails,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => (Nat.mod_add_div ..).symm
  unfold digit
  rw [t,pow_succ, mul_assoc,Nat.add_mul_div_left _ _ (by simp),Nat.add_mul_mod_self_left]

end WilliamsSSE.Paper.Machine
end
