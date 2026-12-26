import Paper.SignedVector

/-!
# The two private edges at the midpoint of the phase calculation

The calculation on coefficients works on every sufficiently late finite
cut. It does not depend on choices of subdivision or of path labels.
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Decoration
open Williams Williams.Rounding Williams.Crossing Matrix
open PowerSeries Rounding.Hub Phase Estimate Finset
variable {I J : Type} [Fintype I] [DecidableEq I] [DecidableEq J] [Fintype J]
variable {p : Matching I J} {U V : Finset J}
  {k N : ℕ} {r R f : ℝ} {A B D H : Matrix I I S} {L : I → S}
  {d e : J → ℕ} {s : Estimate.Scale} {α β : I → ℤ} {x y : I → ℝ}
  {P Q T : I → S} {z w : S}

open Subdivision
abbrev HubMatrix (I : Type) := Matrix (Option I) (Option I) S

def SplitEdges (N : ℕ) (p : Matching I J) (d e : J → ℕ) (U : HubMatrix I) :=
  ∀ a, d a + e a ≤ N →
    coeff (d a) ((1-U) (some (p.src a)) (some (p.aux a))) = 1 ∧
    coeff (e a) ((1-U) (some (p.aux a)) (some (p.src a))) = 1

theorem split_values (h : Cut p L d e) (a : J) :
    let M := p.mix univ (negPow d) * start L * (p.mix univ (negPow e))ᵀ
    (1-M) (p.src a) (p.aux a) = X^(d a) ∧ (1-M) (p.aux a) (p.src a) = X^(e a) := by
  intro M
  have na (j : J) : p.aux a ≠ p.src j := (p.apart j a).symm
  unfold M
  rw [p.crossing _ _ _ _ h.atLoop h.empty]
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.one_apply,start,diagonal_apply,
    Matrix.transpose_apply,p.off_at,p.off_other _ _ na,negPow,Finset.mem_univ,
    p.apart,na,if_false,if_true,and_self,zero_add,add_zero,sub_neg_eq_add]

theorem split_edges (h : Cut p L d e) (hk : N < k)
    (t : Estimate.Profile s r R k 7 15 α β H x y)
    (v : Radii s r R k) (l : Separated p α) (m : Separated p β)
    (a : Zones α) (b : Zones β) (j : ℕ) (large : N ≤ j)
    (P Q : I → S) :
    SplitEdges N p d e (sectionAt w j
      (p.mix univ (negPow d) * (start L-H) * (p.mix univ (negPow e))ᵀ) P Q) := by
  have g := (split_profile t v l m univ univ d e).uniform a b
  intro u r
  have h₁ : d u ≤ N := by omega
  have h₂ : e u ≤ N := by omega
  rw [cut_early _ _ _ _ _ _ (h₁.trans large),cut_early _ _ _ _ _ _ (h₂.trans large),
    Matrix.mul_sub,Matrix.sub_mul,sub_sub_eq_add_sub]
  obtain ⟨i,z⟩ := split_values h u
  rw [add_sub_right_comm,Matrix.add_apply,Matrix.add_apply,i,z,map_add,map_add,
    (g.cells _ _).deep _ (h₁.trans_lt hk),(g.cells _ _).deep _ (h₂.trans_lt hk)]
  simp

end WilliamsSSE.Paper.Decoration
end
