import Paper.CollarBlock

/-! # Trace cancellation to twice the original precision -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Collar
open Williams WilliamsSSE.Bridge Polynomial
open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Williams.Congruence Matrix
open Williams.StationaryTriangles Filter
open WilliamsSSE.Delay WilliamsSSE.Detection
open Factorial
variable {N k : ℕ} {I : Type} [Fintype I] [DecidableEq I]
variable {e : I ↪ ℕ} {v₀ : St (RingAt k)} {M : Type} [AddCommGroup M] [Module Z M]
  {P Q A B : Matrix I I Z} {g y : I → M}
open WilliamsSSE.Rotation (ids)
variable {V : M2} {W : M3} {b : Z}

variable {a : Matrix (Fin 2) Unit Z}

theorem diagonal_entry (h : (reduce k).mapMatrix V=1) (i j : Fin 2) :
    reduce k (V i j) = (1 : Matrix (Fin 2) (Fin 2) (RingAt k)) i j :=
  congrFun (congrFun h i) j

theorem diagonal_low (h : (reduce k).mapMatrix V=1) (i : Fin 2) :
    reduce k (V i i-1)=0 := by rw [map_sub,diagonal_entry h,one_apply_eq,map_one,sub_self]

theorem diagonal_sum (h : (reduce k).mapMatrix V=1) (d : V.det=1) :
    reduce (k+k) (V 1 1) + (reduce (k+k) (V 0 0) - 1) = 1 := by
  have u : reduce k (V 0 1)=0 := by rw [diagonal_entry h];simp
  have v : reduce k (V 1 0)=0 := by rw [diagonal_entry h];simp
  have e := congrArg (reduce (k+k)) d
  rw [det_fin_two,map_sub,square_zero u v,sub_zero,map_mul,map_one] at e
  have t := square_zero (diagonal_low h 0) (diagonal_low h 1)
  rw [map_mul,map_sub,map_sub,map_one] at t
  linear_combination e-t

theorem deep_add (r : reduce k b=0) : (reduce k).mapMatrix (b • cm adjust)=0 := by
  apply Matrix.ext
  intro i j
  change reduce k (b * cm adjust i j)=0
  rw [map_mul,r,zero_mul]

theorem clean_left (h : (reduce k).mapMatrix V=1) (d : V.det=1)
    (l : (reduce k).mapMatrix (left V a)=1) :
    Clean k ∅ (correction (V 0 0-1)*left V a) := by
  have w := diagonal_low h 0
  have z := deep_add w
  refine ⟨by rw [map_mul,correction,map_add,map_one,z,l,add_zero,one_mul],?_⟩
  intro i j r
  simp only [Finset.notMem_empty,false_or] at r
  subst j
  have e := congrFun (congrFun (Factorial.changed z l) i) i
  change reduce (k+k) ((correction _ * left V a) i i) =
    reduce (k+k) (left V a i i)+reduce (k+k) ((V 0 0-1)*cm adjust i i) at e
  rw [e,one_apply_eq]
  rcases i with (i|⟨⟩)
  · fin_cases i
    · simp [left,cm,adjust]
    · simpa [left,cm,adjust] using diagonal_sum h d
  simp [left,cm,adjust]


end WilliamsSSE.Paper.Collar
end
