import Paper.OrbitDrift
import Paper.OrbitPhaseBits

/-! # Converting a positive scalar into a positive column at an explicit time -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Matrix Finset _root_.WilliamsSSE.Paper.Oscillation Perron Williams.PositiveDelay
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {P : Matrix J J ℕ} {A : Matrix I I ℕ} {w x : J → ℝ} {r : ℝ} {m n q k N : ℕ}
  {ι : J → I} {y : I → ℤ} {j : J} {z : ℂ}
variable {v : ℕ → J → ℝ} {a b : J → ℝ} {i l K t : ℕ}

theorem normal_power (p : Normal P r w x j)
    (s : ∀ i j, 0 < (P^q) i j) (g : ∀ i j, (P^q) i j ≤ K) :
    Positive (realM P^q) x (r^q) j K := by
  have lo (i j : J) : (1:ℝ) ≤ (realM P^q) i j := by
    rw [realM_pow]
    change (1:ℝ) ≤ (↑((P^q) i j) : ℝ)
    exact_mod_cast (s i j : 1 ≤ (P^q) i j)
  have hi (i j : J) : (realM P^q) i j ≤ K := by
    rw [realM_pow]
    exact Nat.cast_le.mpr (g i j)
  exact ⟨lo,hi,p.pos,p.top,p.le,pow_pos (zero_lt_one.trans_le p.weight.rate) _,
    power_right p.eigen q⟩

def mixTime (e K q l : ℕ) := q * samples e K 1 l

theorem reaches (p : Normal P r w x j)
    (s : ∀ i j, 0 < (P^q) i j) (g : ∀ i j, (P^q) i j ≤ K)
    (h : ∀ i, |a i| ≤ 2^l) (z : ((2:ℝ)^l)⁻¹ ≤ w ⬝ᵥ a) (i : J) :
    0 < ((realM P)^(mixTime (Fintype.card J) K q l) *ᵥ a) i := by
  have e : Nonempty J := ⟨j⟩
  let R : Matrix J (Fin 1) ℝ := of fun i _ => a i
  have w' : R *ᵥ (fun _ => 1) = a := by
    funext i
    simp [R,mulVec,dotProduct]
  have t : 0 < w ⬝ᵥ a := lt_of_lt_of_le (by positivity) z
  have z' : ((Fintype.card J:ℝ)*2^l)⁻¹ ≤ |w ⬝ᵥ a| := by
    apply le_trans _ (z.trans (le_abs_self _))
    apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
    exact le_mul_of_one_le_left (by positivity)
      (by exact_mod_cast (Fintype.card_pos (α:=J) : 1 ≤ Fintype.card J))
  have v := time_sign (R:=R) (normal_power p s g) p.weight.pos p.weight.sum
    (power_left p.weight.mul q) (fun i _ => h i) (by rw [w'];exact z') i
  rw [w',Fintype.card_fin,← pow_mul] at v
  exact pos_of_mul_pos_right v t.le

omit [DecidableEq J] in
theorem positive_observation (p : Weight (realM P) w r)
    (b : 2 ≤ k) (z : Orbit.margin k ≤ scalarSeq A y ι w r i) :
    Orbit.margin k ≤ w ⬝ᵥ phaseAt A y ι i := by
  have t : 0 < r := zero_lt_one.trans_le p.rate
  have w' := margin_pos b
  unfold scalarSeq at z
  have g := mul_le_mul_of_nonneg_left z (pow_pos t i).le
  rw [← mul_assoc,← mul_pow,mul_inv_cancel₀ t.ne',one_pow,one_mul] at g
  exact (le_mul_of_one_le_left w'.le (one_le_pow₀ p.rate)).trans g

end WilliamsSSE.Paper.Orbit
end
