import Paper.LocalityRows

/-! # The square-zero ideal between two successive truncation depths -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Locality
open Williams Williams.StationaryTriangles WilliamsSSE.Calm WilliamsSSE.Bridge
open Matrix Polynomial WilliamsSSE.Delay WilliamsSSE.Elementary Filter
variable {I : Type} [Fintype I] [DecidableEq I] {M : Type} [AddCommGroup M] [Module Z M]
  {N m k d w H : ℕ} {A B D C E T : Block I} {a b : I → M}
  {s : I → ℤ} {P Q : Matrix I I Z}
open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Congruence Williams.Congruence.Slots
variable {e : I ↪ ℕ} {U V W : Matrix I I Z}

abbrev Jet (k : ℕ) := RingAt (k+k)

def Van {k : ℕ} (x : Jet k) : Prop := tau (k+k)^k ∣ x

variable {x y : Jet k}

theorem Van.zero : Van (0 : Jet k) := dvd_zero _

theorem Van.add (a : Van x) (b : Van y) : Van (x+y) := dvd_add a b

theorem Van.neg (a : Van x) : Van (-x) := dvd_neg.mpr a

theorem Van.right (a : Van x) (z : Jet k) : Van (x*z) := dvd_mul_of_dvd_left a z

theorem Van.left (a : Van x) (z : Jet k) : Van (z*x) := dvd_mul_of_dvd_right a z

theorem Van.sum {α : Type} {s : Finset α} {f : α → Jet k}
    (a : ∀ i ∈ s, Van (f i)) : Van (∑ i ∈ s, f i) := Finset.dvd_sum a

theorem Van.kill (a : Van x) (b : Van y) : x*y=0 := by
  obtain ⟨u,rfl⟩ := a
  obtain ⟨v,rfl⟩ := b
  rw [mul_mul_mul_comm,← pow_add,tau_nil,zero_mul]

def Thick {k : ℕ} (A : Matrix I I (Jet k)) : Prop := ∀ i j, Van (A i j)

variable {F G : Matrix I I (Jet k)}

omit [Fintype I] [DecidableEq I] in
theorem Thick.zero : Thick (0 : Matrix I I (Jet k)) := fun _ _ => Van.zero

omit [Fintype I] [DecidableEq I] in
theorem Thick.add (a : Thick F) (b : Thick G) : Thick (F+G) :=
  fun i j => (a i j).add (b i j)

omit [Fintype I] in
theorem Thick.single (i j : I) (a : Van x) : Thick (Matrix.single i j x) := by
  intro u v
  rw [Matrix.single_apply]
  split
  · exact a
  · exact Van.zero

omit [DecidableEq I] in
theorem Thick.left (a : Thick F) (G : Matrix I I (Jet k)) : Thick (G*F) := by
  intro i j
  rw [Matrix.mul_apply]
  exact Van.sum fun p _ => (a p j).left _

omit [DecidableEq I] in
theorem Thick.right (a : Thick F) (G : Matrix I I (Jet k)) : Thick (F*G) := by
  intro i j
  rw [Matrix.mul_apply]
  exact Van.sum fun p _ => (a i p).right _

omit [DecidableEq I] in
theorem Thick.kill (a : Thick F) (b : Thick G) : F*G=0 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.zero_apply]
  exact Finset.sum_eq_zero fun p _ => (a i p).kill (b p j)

end WilliamsSSE.Paper.Locality
end
