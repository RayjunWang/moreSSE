import Paper.TransportPair

/-! # Placing finite rectangular steps in a common frame -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Transport
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open Williams.Congruence Williams.Congruence.Slots WilliamsSSE.Bridge
open Williams.StationaryTriangles Layers SchurLift
variable {n N k K : ℕ} {e : Fin n ↪ ℕ} {h : 0 < N}
  {M : Type} [AddCommGroup M] [Module Z M]
  {P Q D : Matrix (Fin n) (Fin n) Z} {a b c : Fin n → M}
  {U V W : St (RingAt N)} {v w : SG.Vector N}
open Matrix Finset
variable {m d l : ℕ} {X : Fin m ↪ Fin n} {Y : Fin d ↪ Fin n}
  {T : Fin l ↪ Fin n} {R : Type} [CommRing R]

def Apart (X : Fin m ↪ Fin n) (Y : Fin d ↪ Fin n) := ∀ i j, X i ≠ Y j

theorem Apart.symm (a : Apart X Y) : Apart Y X :=
  fun j i => (a i j).symm

def inclusion (X : Fin m ↪ Fin n) : Matrix (Fin n) (Fin m) R :=
  of fun i j => if X j=i then 1 else 0

def spread (X : Fin m ↪ Fin n) (Y : Fin d ↪ Fin n) (A : Matrix (Fin m) (Fin d) R) :=
  inclusion X * A * (inclusion Y)ᵀ

theorem orthogonal (a : Apart X Y) : (inclusion (R:=R) X)ᵀ * (inclusion Y : Matrix _ _ R)=0 := by
  ext i j
  simp [Matrix.mul_apply,inclusion,a i j]

theorem retract (X : Fin m ↪ Fin n) : (inclusion (R:=R) X)ᵀ * (inclusion X : Matrix _ _ R)=1 := by
  ext i j
  simp [Matrix.mul_apply,inclusion,X.injective.eq_iff,Matrix.one_apply,eq_comm]

theorem multiply (A : Matrix (Fin m) (Fin d) R) (B : Matrix (Fin d) (Fin l) R) :
    spread X Y A * spread Y T B=spread X T (A*B) := by
  rw [spread,spread,spread,Matrix.mul_assoc,← Matrix.mul_assoc _ (inclusion Y * B),
    ← Matrix.mul_assoc (inclusion Y)ᵀ,retract,Matrix.one_mul]
  simp only [Matrix.mul_assoc]

theorem vanish {p : ℕ} {U : Fin p ↪ Fin n} (t : Apart Y T)
    (A : Matrix (Fin m) (Fin d) R) (B : Matrix (Fin l) (Fin p) R) :
    spread X Y A * spread T U B=0 := by
  rw [spread,spread,Matrix.mul_assoc,← Matrix.mul_assoc _ (inclusion T * B),
    ← Matrix.mul_assoc (inclusion Y)ᵀ,orthogonal t,Matrix.zero_mul,Matrix.zero_mul,Matrix.mul_zero]

theorem spread_scale (x : R) (A : Matrix (Fin m) (Fin d) R) :
    spread X Y (x • A)=x • spread X Y A := by
  rw [spread,spread,Matrix.mul_smul,Matrix.smul_mul]

theorem shear_det (a : Apart X Y) (A : Matrix (Fin m) (Fin d) R) :
    (1+spread X Y A).det=1 := by
  rw [spread,Matrix.det_one_add_mul_comm,← Matrix.mul_assoc,orthogonal a.symm,
    Matrix.zero_mul,add_zero,Matrix.det_one]

theorem minus_det (a : Apart X Y) (A : Matrix (Fin m) (Fin d) R) :
    (1-spread X Y A).det=1 := by
  rw [spread,Matrix.det_one_sub_mul_comm,← Matrix.mul_assoc,orthogonal a.symm,
    Matrix.zero_mul,sub_zero,Matrix.det_one]

theorem inclusion_vec (Y : Fin d ↪ Fin n) (f : Fin n → R) :
    (inclusion Y)ᵀ *ᵥ f = f ∘ Y := by
  funext i
  simp [inclusion,Matrix.mulVec,dotProduct]

theorem spread_apply (X : Fin m ↪ Fin n) (Y : Fin d ↪ Fin n)
    (A : Matrix (Fin m) (Fin d) R) (f : Fin n → R) (i : Fin m) :
    (spread X Y A *ᵥ f) (X i) = ∑ j, A i j * f (Y j) := by
  rw [spread,← Matrix.mulVec_mulVec,inclusion_vec,← Matrix.mulVec_mulVec]
  simp [inclusion,Matrix.mulVec,dotProduct,X.injective.eq_iff]

theorem spread_zero (A : Matrix (Fin m) (Fin d) R) (f : Fin n → R) (i : Fin n)
    (u : ∀ j, X j ≠ i) : (spread X Y A *ᵥ f) i=0 := by
  rw [spread,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  simp [Matrix.mulVec,dotProduct,inclusion,u]

end WilliamsSSE.Paper.Transport
end
