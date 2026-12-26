import Paper.SmallBlocks

/-! # The common initial jet and the inverse lift -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.SmallGraphs
open Williams WilliamsSSE.Bridge Polynomial
open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Symbols
variable {N n j m k : ℕ} {u v z : Z} {R : Type} [CommRing R]
open Factorial
open Williams.PositiveDelay
variable {i d h : ℕ}

open Matrix Williams.StationaryTriangles
variable {M : Type} [AddCommGroup M] [Module Z M]
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {K : Type} [CommSemiring K]
open Williams.Components hiding drop
open Williams.Subdivision
variable {G : ℕ → Matrix I I ℕ}
variable {S : ℕ → Matrix Slot Slot ℕ} {p : ℕ → ℕ} {V : M2} {f : Z} {s : Slot → Z}
open Williams.Congruence Filter WilliamsSSE.Delay
open WilliamsSSE.Rotation (ids)
variable {a b : SG.Vector N} {H : ℕ}
variable {l : List ℕ} {c : PairTable}

theorem low_table (u : ∀ i j, ∀ n : Fin N, (c i j).getD n.val 0 = 0) :
    (reduce (N+1)).mapMatrix (twoRows c) = 1 := by
  have b (i j : Fin 2) : reduce (N+1) (poly (c i j)) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.mem_span_singleton.mpr
    apply Polynomial.X_pow_dvd_iff.mpr
    rintro (_|n) hn
    · exact poly_zero _
    exact (poly_coeff _ n).trans (u i j ⟨n,by omega⟩)
  rw [twoRows,map_add,map_one]
  apply add_eq_left.mpr
  exact Matrix.ext fun i j => b i j

theorem Tagged.adj (u : Tagged V a) : Tagged V.adjugate (-a) := by
  obtain ⟨h,w,t,r,z⟩ := u
  have d := Detection.backward t.det
  refine ⟨h,w⁻¹,⟨Detection.adj_det t.det, Detection.adj_stable t.det t.stable,?_⟩,?_,?_⟩
  · obtain ⟨g,b,x⟩ := t.word
    exact ⟨_,Congruence.Slots.inv_display b d,by rw [map_inv,x]⟩
  · have q := congrArg (reduce (N+1)).mapMatrix d
    rwa [map_mul,r,Matrix.mul_one,map_one] at q
  rw [map_inv,z,Layers.encode_neg]
  rfl

theorem swapped (t : R) (e : t^3=0) :
    top t (t^2) * top (t^2) (-t) = top (t^2) t := by
  have b : t*t^2=0 := by rwa [← pow_succ']
  have r : top (t^2) (-t) = (top (t^2) t)⁻¹ := by
    have f := bracket_mul (root 1 0 t) (root 0 1 (t^2))
    have h := inverse_reverse f (opp_comm (by decide : 1 ≠ 0) b _)
    rw [top,opp,rneg (by decide : 1 ≠ 0)]
    exact (bracket_eq h).trans (bracket_swap _ _)
  rw [r,top_power t t 1 b,pow_one,← pow_two,pow_two (top _ _),mul_inv_cancel_right]

end WilliamsSSE.Paper.SmallGraphs
end

