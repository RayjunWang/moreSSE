import Paper.RenewalSymbol

/-! # Reading off a generator at each lower truncation -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Renewal
open Williams WilliamsSSE.Bridge Polynomial Finset
variable {h k m d i : ℕ} {p : ℕ → ℕ} {f : Z}
open Williams.Restriction Williams.Restriction.Stable Williams.Congruence Matrix
open Williams.Congruence.Slots Williams.Restriction.Truncation
open WilliamsSSE.Rotation
variable {c : Z}

open Williams.Layer Williams.PositiveDelay
variable {j : ℕ} {g : Fin m → Space f} {A : Signed.Mat m m}

theorem scalar_price (s : Model (turn (ints A)) g)
    (q : f.coeff 0 = 1) (hj : 0 < j) (e : f-X = unitPoly (j+1)*c)
    (v : reduce (j+1) f = 1) :
    price (SG.rule (j+1)) (ints A) (ints A) g
        (times (red f (unitPoly (j+1))) ∘ g) = SG.rotation (j+1) (j+1) 1 := by
  let n := j+1
  let u := times (red f (unitPoly (j+1)))
  have h : red f (unitPoly (j+1)) * red f (partner (j+1) c) = 1 := by
    rw [← map_mul,pair (Nat.succ_pos _) e,map_add,map_mul,vanishes,mul_zero,add_zero,map_one]
  have b : Function.Bijective u := times_bij h
  obtain ⟨r,w⟩ := inverse_at ((n+1)+(n+1)) q
  let a := scalarLift w (Nat.succ_pos _) e
  have z := Layers.compare_action (Nat.succ_pos j) (Nat.lt_succ_self n)
    (based q) (diagonal_model f) b a s
  have y : (1 : Fin (j+1)).val = 1 := by
    change 1 % (j+1) = 1
    exact Nat.mod_eq_of_lt (by omega)
  apply (Layers.encode_bijective (Nat.succ_pos j)).1
  apply Subtype.ext
  rw [← neg_neg (price _ _ _ g _),← price_neg _ s (Phase.names_model s b),
    Layers.encode_neg,Subgroup.coe_inv,z,projected w hj e v,inv_inv,
    Layers.encode_rotation,y,pow_one]

theorem initial_price (s : Model (turn (ints A)) g)
    (q : f.coeff 0 = 1) (hj : 0 < j) (e : f-X = unitPoly (j+1)*c)
    (v : reduce (j+1) f = 1)
    (hu : red f (unitPoly (j+1)) ∈ cone s) (hv : red f (partner (j+1) c) ∈ cone s) :
    ∃ y : Stationary.Actions A A, Stationary.value (j+1) y =
      QuotientAddGroup.mk (SG.rotation (j+1) (j+1) 1) := by
  have t : red f (unitPoly (j+1)) * red f (partner (j+1) c) = 1 := by
    rw [← map_mul,pair (Nat.succ_pos _) e,map_add,map_mul,vanishes,mul_zero,add_zero,map_one]
  simpa only [scalar_price s q hj e v] using actual_price (j+1) s hu hv t

end WilliamsSSE.Paper.Renewal
end
