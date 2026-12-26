import Paper.RenewalPrice
import Paper.TriangularQuotient

/-! # Sharpness at every stopping level -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Renewal
open Williams WilliamsSSE.Bridge Polynomial Finset
variable {h k m d i : ℕ} {p : ℕ → ℕ} {f : Z}

open Williams.Restriction.Truncation Stationary

theorem Width.low (q : Width h k) (z : d ≤ h) :
    reduce d (1-window h k) = 1 := by
  have u := q.length
  have e : reduce d X = tau d := rfl
  rw [window,map_sub,map_one,map_sub,map_add,map_mul,map_mul,map_pow,map_pow,map_pow,e,
    pow_eq_zero_of_le z (tau_nil d),pow_eq_zero_of_le (show d ≤ k by omega) (tau_nil d),
    pow_eq_zero_of_le (show d ≤ k+1 by omega) (tau_nil d)]
  simp

theorem Width.supplies (q : Width h k) (j : ℕ) (a : 0 < j) (b : j < h)
    (w : j+1+(j+1) ∣ k) :
    hit (graph (h+k-2) (weights h k)) (j+1) (SG.rotation (j+1) (j+1) 1) := by
  let f := 1-window h k
  have s := realization (f:=f) (congrArg (fun x : Z => 1-x) q.identity.symm)
  obtain ⟨c,e⟩ := divisible h w
  have eq : f-X = unitPoly (j+1)*c := e
  have t : f.coeff 0 = 1 := by
    have := q.min
    rw [show f = 1-window h k from rfl,coeff_sub,q.zero (.inl (by omega))]
    simp
  obtain ⟨hu,hv,_⟩ := q.positive_pair rfl (variable_mem s) (Nat.succ_pos j) eq
  exact initial_price s t a eq (q.low b) hu hv

def rank (m : ℕ) := m+1+size (m+1)-2
def instanceAt (m : ℕ) := graph (rank m) (weights (m+1) (size (m+1)))

theorem setup (hm : 2 ≤ m) :
    Components.PrimitiveGraph (instanceAt m) ∧
    (∀ d : ℕ, ∀ [NeZero d], 0 < Periods.count d (instanceAt m) ↔ m < d) ∧
    SG.group (instanceAt m) m = ⊥ ∧
    ∀ v, hit (instanceAt m) m v := by
  have q := size_width (m+1) (by omega)
  refine ⟨primitive q.band,fun d _ => periods q.band,no_observations q.band (by omega),?_⟩
  apply triangular (fun j hj => no_observations q.band (by omega))
  exact fun j a b => q.supplies j a (by omega) (size_dvd (by omega) (by omega))

theorem sharp (m : ℕ) (hm : 2 ≤ m) :
    let A := instanceAt m
    Components.PrimitiveGraph A ∧
    (∀ d : ℕ, ∀ [NeZero d], 0 < Periods.count d A ↔ m < d) ∧
    ∃ H : Subgroup (automorphisms A), ∃ _ : H.Normal,
      (∀ x, x ∈ H ↔ WordAction x.val) ∧
      Nonempty ((automorphisms A ⧸ H) ≃* Multiplicative (SG.Vector m)) := by
  obtain ⟨a,b,c,u⟩ := setup hm
  exact ⟨a,b,full_image a (fun d _ w => (b d).mpr w) c u⟩

end WilliamsSSE.Paper.Renewal
end
