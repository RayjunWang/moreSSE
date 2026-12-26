import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

/-!
# An integral factorization of a nonnegative rank-one matrix

The only division is by a common column gcd and a nonzero matrix
entry. The factors have one column and one row respectively.
-/

set_option autoImplicit false
namespace WilliamsSSE.Paper.Outer
open Matrix

variable {I : Type} [Fintype I]

theorem factors (B : Matrix I I ℕ) (k : I) (h : 0 < B k k)
    (hm : ∀ i j s t, B i j * B s t = B i t * B s j) :
    ∃ (U : Matrix I (Fin 1) ℕ) (V : Matrix (Fin 1) I ℕ),
      U * V = B ∧ 0 < U k 0 ∧ 0 < V 0 k := by
  let c := B k k
  let x : I → ℕ := fun i => B i k
  let y : I → ℕ := fun j => B k j
  let g := Finset.univ.gcd x
  have hg : ∀ i, g ∣ x i := fun i => Finset.gcd_dvd (Finset.mem_univ i)
  have hy (j) : c ∣ g * y j := by
    have hd : c ∣ Finset.univ.gcd (fun i => x i * y j) := by
      apply Finset.dvd_gcd
      intro i _
      exact ⟨B i j,by unfold x y c; rw [← hm i j k k,Nat.mul_comm]⟩
    rw [Finset.gcd_mul_right] at hd
    simpa [g] using hd
  let U : Matrix I (Fin 1) ℕ := Matrix.of fun i _ => x i / g
  let V : Matrix (Fin 1) I ℕ := Matrix.of fun _ j => g * y j / c
  have ht (i j) : U i 0 * V 0 j = B i j := by
    apply Nat.eq_of_mul_eq_mul_right h
    calc
      _ = U i 0 * (V 0 j * c) := Nat.mul_assoc _ _ _
      _ = (x i / g) * (g * y j) :=
        congrArg (fun z => x i / g * z) (Nat.div_mul_cancel (hy j))
      _ = x i * y j := by rw [← Nat.mul_assoc,Nat.div_mul_cancel (hg i)]
      _ = B i j * B k k := (hm i j k k).symm
  have hp : 0 < U k 0 * V 0 k := by rw [ht]; exact h
  refine ⟨U,V,?_,Nat.pos_of_mul_pos_right hp,Nat.pos_of_mul_pos_left hp⟩
  ext i j
  simpa [Matrix.mul_apply] using ht i j

def scalar (q : ℕ) : Matrix (Fin 1) (Fin 1) ℕ := Matrix.of fun _ _ => q

@[simp] theorem scalar_apply (q : ℕ) (i j : Fin 1) : scalar q i j = q := rfl

theorem scalar_pow (q n : ℕ) : scalar q ^ n = scalar (q^n) := by
  induction n with
  | zero =>
    ext i j
    simp [pow_zero,Subsingleton.elim i j]
  | succ n ih =>
    rw [pow_succ,ih,pow_succ]
    ext i j
    simp [Matrix.mul_apply]

omit [Fintype I] in
theorem left_scalar (q : ℕ) (V : Matrix (Fin 1) I ℕ) :
    scalar q * V = q • V := by
  ext i j
  have e : i = 0 := Subsingleton.elim _ _
  simp [Matrix.mul_apply,e]

omit [Fintype I] in
theorem right_scalar (q : ℕ) (U : Matrix I (Fin 1) ℕ) :
    U * scalar q = q • U := by
  ext i j
  have e : j = 0 := Subsingleton.elim _ _
  simp [Matrix.mul_apply,e,Nat.mul_comm]

omit [Fintype I] in
theorem cancel_left (U : Matrix I (Fin 1) ℕ) {k : I} (h : 0 < U k 0)
    {J : Type} {X Y : Matrix (Fin 1) J ℕ} (e : U * X = U * Y) : X = Y := by
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  apply Nat.eq_of_mul_eq_mul_left h
  simpa [Matrix.mul_apply] using congrArg (fun T : Matrix I J ℕ => T k j) e

omit [Fintype I] in
theorem cancel_right (V : Matrix (Fin 1) I ℕ) {k : I} (h : 0 < V 0 k)
    {J : Type} {X Y : Matrix J (Fin 1) ℕ} (e : X * V = Y * V) : X = Y := by
  ext i j
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  apply Nat.eq_of_mul_eq_mul_right h
  simpa [Matrix.mul_apply] using congrArg (fun T : Matrix J I ℕ => T i k) e

variable [DecidableEq I]

theorem later {A : Matrix I I ℕ} {n q : ℕ} (hr : A * A^n = q • (A^n)) (r : ℕ) :
    A^(r+n) = (q^r) • (A^n) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.succ_add,pow_succ',ih,Matrix.mul_smul,hr,smul_smul,pow_succ]

theorem pair {A : Matrix I I ℕ} {n q : ℕ} (hr : A * A^n = q • (A^n))
    {k : I} (U : Matrix I (Fin 1) ℕ) (V : Matrix (Fin 1) I ℕ) (he : U * V = A^n)
    (hu : 0 < U k 0) (hv : 0 < V 0 k) :
    A * U = U * scalar q ∧ scalar q * V = V * A ∧ V * U = scalar q ^ n := by
  have hr' : A^n * A = q • (A^n) := by rw [← pow_succ,pow_succ',hr]
  refine ⟨cancel_right V hv ?_,cancel_left U hu ?_,
    cancel_left U hu (cancel_right V hv ?_)⟩
  · rw [right_scalar,Matrix.mul_assoc,he,hr,Matrix.smul_mul,he]
  · rw [left_scalar,Matrix.mul_smul,← Matrix.mul_assoc,he,hr']
  · rw [scalar_pow,right_scalar,Matrix.smul_mul,he,← Matrix.mul_assoc,he,
      Matrix.mul_assoc,he,← pow_add,later hr]

end WilliamsSSE.Paper.Outer
