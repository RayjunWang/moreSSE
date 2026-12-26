import Paper.NormalInverse

/-! # The inverse relation internal to the matrix algebra of convergent series -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Normalization
open Williams Williams.Rounding Williams.Crossing Williams.Rounding.Hub
open Marker Estimate Perron Duration Filter Timing
open scoped Topology
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {ν ρ R₀ h r R u b : ℝ} {n m k l j N T : ℕ} {t : Pin I} {q : Pin J}

variable {K : Type} [Fintype K] [DecidableEq K]
    {pr : Parameters t q m N l j h ν R₀ ρ}

def inclusion (hr : 0 < r) (K : Type) [Fintype K] [DecidableEq K] :
    Matrix K K (Series.disk hr) →+* Matrix K K Rounding.S :=
  (Series.disk hr).val.toRingHom.mapMatrix

theorem inclusion_inj (hr : 0 < r) : Function.Injective (inclusion hr K) := by
  intro A B e
  exact Matrix.ext fun i j => Subtype.ext (congrArg (fun M => M i j) e)

theorem low_member {s : Scale} {v : K → Rounding.S} (w : LowPart s R k v)
    (hr : 0 < r) (i : K) : v i ∈ Series.disk hr := by
  apply (Series.member hr _).mpr
  change Summable (Rounding.entry r (v i))
  have a : HasSum (Rounding.entry r (v i))
      (∑ n ∈ Finset.range k, Rounding.entry r (v i) n) := by
    apply hasSum_sum_of_ne_finset_zero
    intro n hn
    rw [Finset.mem_range] at hn
    simp [Rounding.entry,w.ends i n (Nat.le_of_not_lt hn)]
  exact a.summable

def InverseBound (T : ℕ) (hr : 0 < r) (v : K → Rounding.S) : Prop :=
  ∃ (z : K → Series.disk hr) (Z : Matrix K K (Series.disk hr)),
    (∀ i, (z i : Rounding.S) = v i) ∧
    (1 - Matrix.diagonal z)*Z = 1 ∧ Z*(1 - Matrix.diagonal z) = 1 ∧
    Series.rowNorm Z ≤ uniformLoss T

theorem Chosen.internal (a : Chosen T pr) (hs : 0 < h) (vs : 0 < ν)
    {v : K → Rounding.S} (w : LowPart pr.s pr.R k v) :
    InverseBound T pr.rad.positive v := by
  let z := fun i => (⟨v i,low_member w pr.rad.positive i⟩ : Series.disk pr.rad.positive)
  obtain ⟨Y,y,u,_⟩ := a.inverse hs vs w
  have eqn : inclusion pr.rad.positive K (Matrix.diagonal z) = Matrix.diagonal v := by
    apply Matrix.ext
    intro i j
    change ((Matrix.diagonal z) i j : Rounding.S) = Matrix.diagonal v i j
    by_cases e : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq,Matrix.diagonal_apply_eq]
    rw [Matrix.diagonal_apply_ne _ e,Matrix.diagonal_apply_ne _ e]
    rfl
  have m : (1 - Matrix.diagonal z) * Y = 1 := by
    apply inclusion_inj pr.rad.positive
    rw [map_mul,map_sub,map_one,eqn]
    exact u
  exact ⟨z,Y,fun _ => rfl,m,mul_eq_one_comm.mp m,y⟩

end WilliamsSSE.Paper.Normalization
end
