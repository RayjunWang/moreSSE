import Paper.OrbitDownstream

/-! # A common budget for every vertex, return length and residue -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Matrix Finset Perron
variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℕ} {i j k : I}
  {m n p q d a b r t N : ℕ}
variable {y : I → ℤ}
open _root_.WilliamsSSE.Paper.Oscillation
open WilliamsSSE.Paper.Forms (Fits)

def width (d a : ℕ) := powered d a d
def inputWidth (d a b : ℕ) := rangeCost d a b d
def parameter (d a b : ℕ) := phaseBits d d (width d a) (inputWidth d a b)
def denseBound (d a : ℕ) := 2^powered d (width d a) (2*d)
def stage (d a b : ℕ) := times d (denseBound d a) (2*d) (2^parameter d a b)
  (width d a) (inputWidth d a b) (parameter d a b)

structure Input (A : Matrix I I ℕ) (y : I → ℤ) (a b : ℕ) : Prop where
  mat : ∀ i j, A i j ≤ 2^a
  vec : ∀ i, (y i).natAbs ≤ 2^b

theorem Input.returned (h : Input A y a b) (p' : Return A i p) (u v : ClassAt (A^p) i) :
    inside (A^p) i u v ≤ 2^width (Fintype.card I) a :=
  wide p'.2.1 h.mat _ _

theorem Input.powered (h : Input A y a b) (p' : Return A i p) (u v : ClassAt (A^p) i) :
    (inside (A^p) i ^ (2*Fintype.card I)) u v ≤ denseBound (Fintype.card I) a := by
  apply le_trans (power_size (h.returned p') _ _ _)
  apply Nat.pow_le_pow_right (by decide)
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (class_card _ _) _)

theorem parameter_bound (w : n ≤ d) (a b : ℕ) :
    phaseCost d n (2^width d a) (2^inputWidth d a b) ≤ 2^parameter d a b := by
  have u : Fits (2^width d a) (width d a) := le_rfl
  have v : Fits (2^inputWidth d a b) (inputWidth d a b) := le_rfl
  exact le_trans (phase_bits d n u v) (Nat.pow_le_pow_right (by decide) (phaseBits_mono w _ _))

def Check (A : Matrix I I ℕ) (y : I → ℤ) (i : I) (p t : ℕ) :=
  ∃ r w x j, Normal (inside (A^p) i) r w x j ∧
    Accept (A^p) (shifted A y t) Subtype.val w r

def Screen (A : Matrix I I ℕ) (y : I → ℤ) :=
  ∀ i p, Return A i p → ∀ t < p, Check A y i p t

end WilliamsSSE.Paper.Orbit
end
