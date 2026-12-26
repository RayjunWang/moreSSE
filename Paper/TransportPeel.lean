import Paper.TransportHighRow

/-! # Reduction of the right-hand operation of the split to a single root -/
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
open Scan
variable {s t : List (Fin n)} {f : Vec (RingAt N)}
  {Y₁ Y₂ : Table (RingAt N)}
open TriangleSymbol
variable {l₁ l₂ r₁ r₂ : St (RingAt N)} {α β γ : ℕ}
variable {A₀ D₀ : Mat n n} {F₀ F₁ F₂ : ℕ → Mat n n}
  {B₀ B₁ B₂ : Matrix (Fin n) (Fin n) Z}

theorem collect_row (D : Matrix (Fin n) (Fin n) Z) (q : Fin n) :
    peg q*D = ∑ j, Matrix.single q j (D q j) := by
  ext i j : 1
  rw [Matrix.sum_apply,peg]
  by_cases t : i=q
  · subst i
    simp [Matrix.single_apply]
  rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ t]
  simp [Ne.symm t]

theorem peel_row (D : Matrix (Fin n) (Fin n) Z) (a : D q q=0) (ne : p ≠ q) :
    1+peg q*D = transvection q p (D q p) *
      (1+∑ j ∈ (Finset.univ.erase q).erase p, Matrix.single q j (D q j)) := by
  have t : Matrix.single q p (D q p)*(∑ j ∈ (Finset.univ.erase q).erase p,
      Matrix.single q j (D q j))=0 := by
    rw [Finset.mul_sum]
    exact sum_eq_zero (fun j _ => Matrix.single_mul_single_of_ne _ _ _ _ ne _)
  rw [collect_row,← add_sum_erase _ _ (mem_univ q),a,Matrix.single_zero,zero_add,
    ← add_sum_erase _ _ (mem_erase.mpr ⟨ne,mem_univ p⟩),transvection,Matrix.add_mul,
    Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,t,add_zero,add_assoc,add_comm (Matrix.single q p _)]

theorem lift_row (D : Matrix (Fin n) (Fin n) Z) (a : D q q=0) (ne : p ≠ q)
    (v : ∀ i, i ≠ p → reduce N (D q i)=0) :
    elementaryLift (1+peg q*D) (fun e => root (e q) (e p) (reduce N (D q p))) := by
  have t := elementaryLift.highRow (N:=N) q (D q) ((Finset.univ.erase q).erase p)
    (by simp) (fun i w => v i (mem_erase.mp w).1)
  rw [peel_row _ a ne]
  simpa only [mul_one] using (elementaryLift.basic ne.symm (D q p) N).mul t

end WilliamsSSE.Paper.Transport
end
