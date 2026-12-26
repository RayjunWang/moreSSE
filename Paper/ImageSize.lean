import Paper.ImageColumns

/-! # A short integral basis from the bound on the generators -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ImageBasis
open Matrix Module WilliamsSSE.Lattice WilliamsSSE.Paper.Prescription
open WilliamsSSE.Paper.Pivot (Z Small)
variable {m n k a b r t d l : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    {M : Matrix (Fin m) J ℤ} {C : Z m k}

def readRow (M : Matrix (Fin m) J ℤ) (i : Fin m) : Dual ℚ (space M) :=
  (LinearMap.proj i).comp (space M).subtype

omit [Fintype J] [DecidableEq J] in
theorem max_exists (M : Matrix (Fin m) J ℤ) : ∃ a, Peak a (readRow M) := by
  apply peak
  exact fun x e => Subtype.ext (funext e)

theorem little (h : Width M t) :
    ∃ k ≤ m, ∃ b : Basis (Fin k) ℚ (space M),
      Forms.Integral (lattice M) b ∧ ∀ i j, |(b j).val i| ≤ ((2^(m+t):ℕ):ℚ) := by
  obtain ⟨a,q⟩ := max_exists M
  let k := finrank ℚ (space M)
  have v : k ≤ m := by simpa [finrank_pi] using (space M).finrank_le
  have y : Model (lattice M) (fun _ : Empty => (0 : Endo (space M))) :=
    ⟨full (fun j => Submodule.subset_span (generator_mem M j)),fun i => i.elim⟩
  have g := q.regular (L:=lattice M) (by
    rintro u ⟨x,hx⟩ i
    exact ⟨(M *ᵥ x) i,congrFun hx.symm i⟩)
  have s : short (lattice M) a ((2^t:ℕ):ℚ) = ⊤ := by
    apply full
    intro j
    apply member (generator_mem _ _)
    apply q.le (by positivity)
    intro i
    change |(M i j:ℚ)| ≤ _
    have e : |M i j| ≤ ((2^t:ℕ):ℤ) := by simpa using (Int.ofNat_le.mpr (h i j))
    exact_mod_cast e
  have d : k*2^t ≤ 2^(m+t) := by
    rw [pow_add]
    exact Nat.mul_le_mul_right _ (v.trans Nat.lt_two_pow_self.le)
  obtain ⟨b,hb,z⟩ := Forms.choose (show finrank ℚ (space M) = k from rfl) y ⟨g,s⟩ d
  exact ⟨k,v,b,hb,fun i j => (q.bound _ i).trans (z.small j)⟩

end WilliamsSSE.Paper.ImageBasis
end
