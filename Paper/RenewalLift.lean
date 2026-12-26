import Paper.RenewalPair
import Paper.ComparisonSelf

/-! # Lifting a scalar unit against a determinant normalizer -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Renewal
open Williams WilliamsSSE.Bridge Polynomial Finset
variable {h k m d i : ℕ} {p : ℕ → ℕ} {f : Z}
open Williams.Restriction Williams.Restriction.Stable Williams.Congruence Matrix
open Williams.Congruence.Slots Williams.Restriction.Truncation
open WilliamsSSE.Rotation
variable {c : Z}

open Williams.Layer
variable {r : RingAt k}

def balance {R : Type} [CommRing R] (y r : R) : St R :=
  swap 0 2 y r * swap 0 2 (-1) (-1)

theorem balances (w : reduce k f * r = 1) :
    Preserves ids (balance (reduce k f) r) ((reduce k).mapMatrix (diag f)) := by
  have s := normal (a:=1-reduce k f) (b:=1) (r:=r) (by simpa using w)
  have e : (reduce k).mapMatrix (diag f) = F (1-reduce k f) 1 := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [diag,F]
  rw [e]
  simpa only [balance,normalizer,mul_one,sub_sub_cancel] using s

def scalarLift (w : reduce k f * r = 1) (hd : 0 < d) (e : f-X = unitPoly d * c) :
    Lifts ids k (diag f) (diag f) (times (red f (unitPoly d)) ∘ marks f) (marks f) where
  toPair := scalarPair hd e
  u := leftWord (unitPoly d) (partner d c)
  v := rightLift (X^(d-1)) c
  left_lift := left _ _
  right_lift := J_displays (unit_eq hd) e
  W := balance (reduce k f) r
  src := balances w
  dst := balances w

theorem balance_low (w : reduce k f * r = 1) (a : d ≤ k) (v : reduce d f = 1) :
    push (downgrade a) (balance (reduce k f) r) = 1 := by
  have t := congrArg (downgrade a) w
  rw [map_mul,map_one,downgrade_reduce,v,one_mul] at t
  have p : push (downgrade a) (balance (reduce k f) r) = balance 1 1 := by
    simp [balance,swap,push_root,downgrade_reduce,t,v]
  rw [p,balance,swap_neg,mul_inv_cancel]

theorem inverse_at (k : ℕ) (q : f.coeff 0 = 1) :
    ∃ r, reduce k f * r = 1 := by
  obtain ⟨b,w⟩ := polynomial_inverse k q
  exact ⟨reduce k b,by rwa [← map_mul]⟩

end WilliamsSSE.Paper.Renewal
end
