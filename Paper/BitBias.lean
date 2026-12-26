import Paper.GoldreichLevin

/-! # Turning a one-bit test into a correlation, with either sign -/
set_option autoImplicit false
noncomputable section
namespace SSEID.Hill
open Game Binding Finset
open scoped Classical
variable {X Y U V J : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V] [Fintype J]
   {m n k d t : ℕ}
open scoped BigOperators

def accept (z : Bool) := hit (z = true)
def polarity (s : Bool) : ℚ := if s then 1 else -1
def prediction (s : Bool) (b : B) (t : B → Bool) : B :=
  if t b = s then b else b+1

theorem bias (t : B → Bool) (x : B) (s : Bool) :
    avg (fun b => hit (prediction s b t = x) - 1/2) =
      polarity s * (accept (t x) - avg (fun v => accept (t v))) := by
  rw [avg_bit,avg_bit]
  have h : (1:B)+1=0 := by decide
  rcases cases_bit x with rfl|rfl <;> cases s <;> cases h₀ : t 0 <;> cases h₁ : t 1 <;>
    simp [prediction,h₀,h₁,polarity,accept,hit,h] <;> norm_num

def advantage (t : Vec n → B → Bool) (x : Vec n) :=
  avg (fun r => accept (t r (inner x r)) - avg (fun b => accept (t r b)))

theorem bias_avg (t : Vec n → B → Bool) (x : Vec n) (s : Bool) :
    avg (fun b => score (fun r => prediction s b (t r)) x - 1/2) =
      polarity s * advantage t x := by
  have eq (b : B) : score (fun r => prediction s b (t r)) x - 1/2 =
      avg (fun r => hit (prediction s b (t r) = inner x r) - 1/2) := by
    rw [avg_sub,avg_const]
    rfl
  simp only [eq]
  rw [avg_swap]
  simp only [bias,avg_mul,advantage]

theorem signed_abs (q : ℚ) : ∃ b, |q| = polarity b * q := by
  rcases le_total 0 q with h|h
  · exact ⟨true,by simp [polarity,abs_of_nonneg h]⟩
  exact ⟨false,by simp [polarity,abs_of_nonpos h]⟩

theorem score_rate (p : Vec n → B) (x : Vec n) {ε : ℚ} (a : 0 < ε)
    (c : (2:ℚ)*n ≤ 2^k*ε^2) :
    score p x - 1/2 ≤ ε + 4*2^k * avg (fun s : Table n k => avg (fun z : Guess k =>
      hit (vote p s z = x))) := by
  by_cases h : 1/2 + ε ≤ score p x
  · have t := (div_le_iff₀ (by positivity : (0:ℚ) < 4*2^k)).mp (goldreich_levin p x a h c)
    rw [mul_comm] at t
    have q : score p x ≤ 1 := avg_bound (fun _ => (hit_bounds _).2)
    linarith
  have t : 0 ≤ avg (fun s : Table n k => avg (fun z : Guess k => hit (vote p s z = x))) :=
    avg_nonneg fun _ => avg_nonneg fun _ => (hit_bounds _).1
  linarith [mul_nonneg (by positivity : (0:ℚ) ≤ 4*2^k) t]

end SSEID.Hill
end
