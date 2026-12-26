import Paper.TransportMultiply

/-! # A polynomial pair for one signed elementary step -/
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

variable {A : Matrix (Fin m) (Fin d) ℤ} {C : Matrix (Fin d) (Fin m) ℤ}
  {a₀ : Fin m → M} {b₀ : Fin d → M}

structure Tracks (A : Matrix (Fin m) (Fin d) ℤ) (C : Matrix (Fin d) (Fin m) ℤ)
    (a₀ : Fin m → M) (b₀ : Fin d → M) : Prop where
  out : Marks.cols a₀ (cm A)=b₀
  back : Marks.cols b₀ (lag C)=a₀

theorem track (g : Model (turn (A*C)) a₀) :
    Tracks A C a₀ (Marks.cols a₀ (cm A)) := by
  refine ⟨rfl,?_⟩
  rw [lag,cols_smul,← cols_mul,← cm_mul]
  exact turn_iff.mp g.kills

def letter (u : Apart X Y) (t : Tracks A C a₀ b₀) :
    Pair (present X (A*C)) (present Y (C*A)) (names X a₀) (names Y b₀) where
  L := (1+spread Y X (lag C))*(1-spread X Y (cm A))
  D := (1-spread X Y (cm A))*(1+spread Y X (lag C))
  eqn := by
    rw [src (Y:=Y),dst (X:=X)]
    exact elementary_equation (vanish u.symm _ _)
  det := by rw [Matrix.det_mul,shear_det u.symm,minus_det u,mul_one]
  det' := by rw [Matrix.det_mul,shear_det u.symm,minus_det u,mul_one]
  act := named_equation (vanish u.symm _ _) (by rw [names_act,t.out]) (by rw [names_act,t.back])
  left := Elementary.mul (stable u.symm _) (stable_sub u _)
  right := Elementary.mul (stable_sub u _) (stable u.symm _)

def upper (e : Fin n ↪ ℕ) (X : Fin m ↪ Fin n) (Y : Fin d ↪ Fin n)
    (A : Matrix (Fin m) (Fin d) ℤ) := shear e X Y (-cm A)
def lower (e : Fin n ↪ ℕ) (X : Fin m ↪ Fin n) (Y : Fin d ↪ Fin n)
    (C : Matrix (Fin d) (Fin m) ℤ) := shear e Y X (lag C)

theorem left_letter (e : Fin n ↪ ℕ) (u : Apart X Y) (t : Tracks A C a₀ b₀) :
    Displays e (lower e X Y C * upper e X Y A) (letter u t).L :=
  (shear_display _ u.symm _).mul (shear_sub _ u _)

theorem right_letter (e : Fin n ↪ ℕ) (u : Apart X Y) (t : Tracks A C a₀ b₀) :
    Displays e (upper e X Y A * lower e X Y C) (letter u t).D :=
  (shear_sub _ u _).mul (shear_display _ u.symm _)

end WilliamsSSE.Paper.Transport
end
