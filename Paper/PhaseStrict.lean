import Paper.PhaseSigns
import Paper.OrbitStrict

/-! # A positive weighted row forces all columns to become positive -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PhaseColor
open WilliamsSSE.Order Corner
variable {E F P : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f x y z : E} {π : E →+* F} {h : ℕ} {μ : E → ℝ}
open Matrix Finset Williams.PositiveDelay WilliamsSSE.Filtered
open _root_.WilliamsSSE.Paper.Oscillation Perron
variable {J : Type} [Fintype J] [DecidableEq J] {k q n : ℕ}
  {B : Matrix J J ℕ} {U V : Matrix J J ℝ} {w a : J → ℝ} {r : ℝ} {j : J}

omit [DecidableEq J] in
theorem uniform (U : Matrix J J ℝ) (w : J → ℝ) (h : ∀ j, 0<(w ᵥ* U) j) :
    ∃ l : ℕ, (∀ i j, |U i j| ≤ 2^l) ∧ ∀ j, ((2:ℝ)^l)⁻¹ ≤ (w ᵥ* U) j := by
  let c := fun p : J × J => |U p.1 p.2|
  let d := fun j => ((w ᵥ* U) j)⁻¹
  have hc (p) : 0 ≤ c p := abs_nonneg _
  have hd (j) : 0 ≤ d j := (inv_pos.mpr (h j)).le
  obtain ⟨l,t⟩ := exists_nat_gt (max (∑ i, c i) (∑ j, d j))
  have e := t.trans (show (l:ℝ)<2^l by exact_mod_cast l.lt_two_pow_self)
  refine ⟨l,fun i j => ?_,fun j => ?_⟩
  · exact (single_le_sum (f:=c) (fun i _ => hc i) (mem_univ (i,j))).trans
      ((le_max_left _ _).trans e.le)
  · have b : ((w ᵥ* U) j)⁻¹ ≤ (2:ℝ)^l :=
      (single_le_sum (f:=d) (fun i _ => hd i) (mem_univ j)).trans
        ((le_max_right _ _).trans e.le)
    simpa using one_div_le_one_div_of_le (inv_pos.mpr (h j)) b

theorem strict (t : Normal B r w a j) (p : ∀ i j, 0<B i j)
    (h : ∀ j, 0<(w ᵥ* U) j) :
    ∃ n : ℕ, ∀ i j, 0 < ((realM B)^n*U) i j := by
  obtain ⟨l,u,v⟩ := uniform U w h
  have b : ∀ i j, 0 < (B^1) i j := by rwa [pow_one]
  let K := ∑ i : J × J, (B^1) i.1 i.2
  have c (i j) : (B^1) i j ≤ K := single_le_sum
    (f:=fun x : J × J => (B^1) x.1 x.2) (fun _ _ => Nat.zero_le _) (mem_univ (i,j))
  refine ⟨Orbit.mixTime (Fintype.card J) K 1 l,fun i j => ?_⟩
  exact Orbit.reaches (a:=fun z => U z j) t b c (fun z => u z j) (v j) i

end WilliamsSSE.Paper.PhaseColor
end
