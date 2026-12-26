import Paper.TransportPad

/-! # The available edges for one row or column operation -/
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

def Can (P : Matrix (Fin n) (Fin n) Z) (i j : Fin n) (x : Z) : Prop :=
  Edge x ∧ Edge ((1-P) i j-x)

theorem Can.swap (u : Can P i j x) : Can Pᵀ j i x := by
  rw [Can,← Matrix.transpose_one (n:=Fin n) (α:=Z),← Matrix.transpose_sub]
  exact u

theorem step_entry (P : Matrix (Fin n) (Fin n) Z) (i j q : Fin n) (x : Z) :
    (1-transvection i j x*P) i q =
      ((1-P) i q - (if j=q then x else 0)) + x*(1-P) j q := by
  simp only [Matrix.sub_apply,transvection_mul_apply_same,Matrix.one_apply]
  split_ifs <;> ring

theorem Edge.value (u : Edge x) : 0 ≤ x.eval 1 := by
  rw [Polynomial.eval_eq_sum,Polynomial.sum]
  exact sum_nonneg fun i _ => by simpa using u.2 i

theorem Edge.take (u : Edge x) (w : x ≠ 0) : ∃ k, 0 < k ∧ 1 ≤ x.coeff k := by
  by_contra! h
  apply w
  ext k
  rw [Polynomial.coeff_zero]
  rcases k with _|k
  · exact u.1
  have a := h (k+1) (by omega)
  have b := u.2 (k+1)
  omega

theorem Can.remove (u : Can P i j x) (vp : Valid (castM P))
    (t : 0 < k) (a : 1 ≤ x.coeff k) :
    Can (transvection i j ((Polynomial.X:Z)^k)*P) i j (x-(Polynomial.X:Z)^k) := by
  refine ⟨u.1.minus t a,?_⟩
  rw [step_entry,if_pos rfl]
  have z := u.2.add ((Edge.power t).mul (legal.mp vp j j))
  convert z using 1
  abel

theorem Can.coeff (u : Can P i j x) (a : 1 ≤ x.coeff k) :
    1 ≤ PowerSeries.coeff k ((1-castM P) i j) := by
  have b := u.2.2 k
  rw [Polynomial.coeff_sub] at b
  rw [← adjacency]
  change 1 ≤ PowerSeries.coeff _ (series _)
  rw [series_coeff]
  exact_mod_cast (show 1 ≤ ((1-P) i j).coeff k by omega)

end WilliamsSSE.Paper.Transport
end
