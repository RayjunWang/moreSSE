import Paper.TransportTake

/-! # Full generator tracking for a shear by a polynomial with natural coefficients -/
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

theorem cast_add (i j : Fin n) (x : Z) :
    castM (transvection i j x)=transvection i j (series x) := by
  ext u v : 1
  simp only [transvection,castM,map_apply,Matrix.add_apply,Matrix.one_apply,Matrix.single_apply]
  split_ifs <;> simp

theorem routed_one (vp : Valid (castM P)) (ne : i ≠ j) (t : 0 < k)
    (s : 1 ≤ PowerSeries.coeff k ((1-castM P) i j)) :
    Valid (castM (transvection i j ((Polynomial.X:Z)^k)*P)) ∧
    Routed (code (castM P)) (code (castM (transvection i j ((Polynomial.X:Z)^k)*P)))
      (castM (transvection i j ((Polynomial.X:Z)^k))) := by
  rw [cast_mul,cast_add,map_pow,series_X]
  exact ⟨valid_shear vp t ne s,code_action vp ne t s⟩

theorem Can.routed {P : Matrix (Fin n) (Fin n) Z} {x : Z} (u : Can P i j x) (vp : Valid (castM P)) (ne : i ≠ j) :
    Valid (castM (transvection i j x*P)) ∧
    Routed (code (castM P)) (code (castM (transvection i j x*P)))
      (castM (transvection i j x)) := by
  by_cases w : x=0
  · subst x
    rw [transvection_zero,Matrix.one_mul,cast_one]
    refine ⟨vp,Marked.id (code_finite vp) _,?_⟩
    rw [← code_dual]
    exact Marked.id (code_finite (valid_swap vp)) _
  obtain ⟨k,t,a⟩ := u.1.take w
  obtain ⟨z,f,g⟩ := routed_one vp ne t (u.coeff a)
  have small := u.remove vp t a
  obtain ⟨z',f',g'⟩ := small.routed z ne
  have eq : transvection i j (x-(Polynomial.X:Z)^k)*transvection i j ((Polynomial.X:Z)^k) =
      transvection i j x := by rw [transvection_mul_transvection_same _ _ ne,sub_add_cancel]
  have F := f.join f'
  have G := g.join g'
  rw [← Matrix.mul_assoc,eq] at z' F G
  rw [← cast_mul,eq] at F
  rw [Matrix.one_mul] at G
  exact ⟨z',F,G⟩
termination_by (x.eval 1).toNat
decreasing_by
  have b := small.1.value
  simp only [Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,one_pow] at b ⊢
  omega

end WilliamsSSE.Paper.Transport
end
