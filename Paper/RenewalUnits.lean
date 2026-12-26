import Paper.RenewalPolynomial

/-! # Producing all scalar units on a single renewal presentation -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Renewal
open Williams WilliamsSSE.Bridge Polynomial Finset
variable {h k m d i : ℕ} {p : ℕ → ℕ} {f : Z}

def run (k : ℕ) : Z := ∑ j ∈ range k, X^j

theorem run_add (a b : ℕ) : run (a+b) = run a + X^a * run b := by
  simp only [run,sum_range_add,pow_add,Finset.mul_sum]

theorem run_divides (u : d+d ∣ k) : (1+X^d : Z) ∣ run k := by
  obtain ⟨l,rfl⟩ := u
  induction l with
  | zero => simp [run]
  | succ l ih =>
    rw [Nat.mul_succ,run_add,run_add d d,
      show run d + X^d * run d = (1+X^d)*run d by ring]
    exact dvd_add ih (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)

theorem window_factor (h k : ℕ) :
    1 - window h k - X = run k * ((X-1)*(X-1) - C 3 * X^h) := by
  have e : run k * (X-1) = X^k-1 := geom_sum_mul X k
  change 1 - (C 3 * (X^h * run k) + X^k - X^(k+1)) - X = _
  rw [mul_sub (run k),← mul_assoc (run k),e,pow_succ]
  ring

theorem divisible (h : ℕ) (u : d+d ∣ k) :
    1+X^d ∣ 1 - window h k - X := by
  rw [window_factor]
  exact dvd_mul_of_dvd_left (run_divides u) _

def unitPoly (d : ℕ) : Z := 1+X^d
def partner (d : ℕ) (c : Z) : Z := 1+X^(d-1)*c

theorem pair (hd : 0 < d) {c : Z} (e : f-X = unitPoly d * c) :
    unitPoly d * partner d c = 1 + X^(d-1) * f := by
  have v : (X:Z)^(d-1)*X = X^d := by rw [← pow_succ,Nat.sub_add_cancel hd]
  rw [partner,mul_add,mul_one,mul_left_comm _ (X^(d-1)),← e,mul_sub,v,unitPoly]
  ring

def size (h : ℕ) := 4*h.factorial

theorem size_dvd (hd : 0 < d) (u : d ≤ h) : d+d ∣ size h := by
  obtain ⟨j,v⟩ := Nat.dvd_factorial hd u
  exact ⟨2*j,by rw [size,v];ring⟩

theorem size_width (h : ℕ) (u : 3 ≤ h) : Width h (size h) := by
  refine ⟨u,?_⟩
  have z := Nat.le_of_dvd (Nat.factorial_pos h) (Nat.dvd_factorial (by omega : 0 < h) le_rfl)
  unfold size
  omega

end WilliamsSSE.Paper.Renewal
end
