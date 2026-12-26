import Paper.TransportMotion

/-! # The two elementary positive operations, with exact lifts -/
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
variable {B : Matrix (Fin m) (Fin m) ℤ} {F : Matrix (Fin d) (Fin d) ℤ}
  {G : Matrix (Fin l) (Fin l) ℤ} {c₀ : Fin l → M} {z z' : SG.Vector N}

open Signed Williams.Components Williams.PositiveDelay Williams.Rounding Williams.Crossing
open Williams.Subdivision Williams.Action Williams.Rounding.Hub
open Filter WilliamsSSE.Delay
variable {E : Mat m m} {J : Mat d d}
variable {i j p q : Fin n} {L : Matrix (Fin n) (Fin n) Z} {x y : Z}

theorem stable_elem (ne : i ≠ j) (x : Z) :
    Elementary.StableWord (transvection i j x) :=
  fun e => ⟨_,Displays.elementary e ne x⟩

theorem Can.row (u : Can P i j x) (ne : i ≠ j) (e : Fin n ↪ ℕ) (N : ℕ) :
    Motion e P (transvection i j x*P) (root (e i) (e j) (reduce N x)) 1 := by
  constructor
  intro M _ _ m E a₀ a t
  obtain ⟨v,f,_⟩ := u.routed t.valid ne
  have r := f.rev (Bridge.finite (transvection i j (-x)))
    (by rw [← cast_mul,transvection_mul_transvection_same _ _ ne,add_neg_cancel,
      transvection_zero,cast_one])
  let b := Marks.cols a (transvection i j (-x))
  refine ⟨b,t.move v r rfl,⟨?_⟩⟩
  exact {
    L := transvection i j x
    D := 1
    eqn := (Matrix.mul_one _).symm
    det := det_transvection_of_ne _ _ ne x
    det' := Matrix.det_one
    act := by
      unfold b
      rw [← cols_mul,transvection_mul_transvection_same _ _ ne,neg_add_cancel,
        transvection_zero,cols_id]
    left := stable_elem ne x
    right := Elementary.identity
    lhs := root (e i) (e j) x
    rhs := 1
    left_lift := Displays.elementary _ ne _
    right_lift := Displays.one _
    src := push_root _ _ _ _
    dst := map_one _ }

theorem Can.column (u : Can P i j x) (ne : i ≠ j) (e : Fin n ↪ ℕ) (N : ℕ) :
    Motion e P (P*transvection i j x) 1 (root (e i) (e j) (reduce N (-x))) := by
  constructor
  intro M _ _ m E a₀ a t
  obtain ⟨v,_,f⟩ := u.swap.routed (valid_swap t.valid) ne.symm
  have z : transvection j i x*Pᵀ=(P*transvection i j x)ᵀ := by
    rw [Matrix.transpose_mul,transvection,transvection,Matrix.transpose_add,
      Matrix.transpose_one,Matrix.transpose_single]
  rw [z] at v f
  change Valid ((castM (P*transvection i j x))ᵀ) at v
  change Marked (Subdivision.flip (code (castM P)ᵀ))
    (Subdivision.flip (code (castM (P*transvection i j x))ᵀ)) _ _ at f
  have z' := valid_swap v
  rw [Matrix.transpose_transpose] at z'
  rw [← code_dual,← code_dual,Matrix.transpose_transpose,Matrix.transpose_transpose] at f
  have g := f.rev (Bridge.finite (1:Matrix (Fin n) (Fin n) Z))
    (by rw [cast_one,Matrix.one_mul])
  refine ⟨a,t.move z' g (cols_id a),⟨?_⟩⟩
  exact {
    L := 1
    D := transvection i j (-x)
    eqn := by rw [Matrix.mul_assoc,transvection_mul_transvection_same _ _ ne,add_neg_cancel,
      transvection_zero,Matrix.mul_one,Matrix.one_mul]
    det := Matrix.det_one
    det' := det_transvection_of_ne _ _ ne _
    act := cols_id a
    left := Elementary.identity
    right := stable_elem ne _
    lhs := 1
    rhs := root (e i) (e j) (-x)
    left_lift := Displays.one _
    right_lift := Displays.elementary _ ne _
    src := map_one _
    dst := push_root _ _ _ _ }

end WilliamsSSE.Paper.Transport
end
