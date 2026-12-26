import Paper.ImageLiteral

/-! # An integral image basis bounded by rank times the generating height -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ImageBasis
open Matrix Module WilliamsSSE.Lattice WilliamsSSE.Paper.Prescription
open WilliamsSSE.Paper.Pivot (Z Small)
variable {m n k a b r t d l : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    {M : Matrix (Fin m) J ℤ} {C : Z m k}

theorem in_box {H : ℕ} (h : ∀ i j, (M i j).natAbs ≤ H) :
    ∃ k ≤ m, ∃ b : Basis (Fin k) ℚ (space M),
      Forms.Integral (lattice M) b ∧ ∀ i j, |(b j).val i| ≤ ((k*H:ℕ):ℚ) := by
  obtain ⟨a,q⟩ := max_exists M
  let k := finrank ℚ (space M)
  have v : k ≤ m := by simpa [finrank_pi] using (space M).finrank_le
  have y : Model (lattice M) (fun _ : Empty => (0 : Endo (space M))) :=
    ⟨full (fun j => Submodule.subset_span (generator_mem M j)),fun i => i.elim⟩
  have g := q.regular (L:=lattice M) (by
    rintro u ⟨x,hx⟩ i
    exact ⟨(M *ᵥ x) i,congrFun hx.symm i⟩)
  have s : short (lattice M) a (H:ℚ) = ⊤ := by
    apply full
    intro j
    apply member (generator_mem _ _)
    apply q.le (by positivity)
    intro i
    change |(M i j:ℚ)| ≤ _
    have e : |M i j| ≤ (H:ℤ) := by simpa using (Int.ofNat_le.mpr (h i j))
    exact_mod_cast e
  obtain ⟨b,hb,z⟩ := Forms.choose (show finrank ℚ (space M) = k from rfl) y ⟨g,s⟩ (le_refl (k*H))
  exact ⟨k,v,b,hb,fun i j => (q.bound _ i).trans (z.small j)⟩

theorem rank_height {H : ℕ} (h : ∀ i j, (M i j).natAbs ≤ H) :
    ∃ k ≤ m, ∃ C : Z m k, Base M C ∧ ∀ i j, (C i j).natAbs ≤ k*H := by
  obtain ⟨k,e,c,w,p⟩ := in_box h
  have v (j : Fin k) : ∃ x, rat (M *ᵥ x) = (c j).val := w.1 j
  choose f z using v
  let C : Z m k := Matrix.of fun i j => (M *ᵥ f j) i
  have t' : Presents c C := z
  refine ⟨k,e,C,t'.generates w,fun i j => ?_⟩
  have v' := p i j
  rw [← t' j] at v'
  change |(C i j:ℚ)| ≤ _ at v'
  have s : |C i j| ≤ ((k*H:ℕ):ℤ) := by exact_mod_cast v'
  rw [← Int.natCast_natAbs] at s
  exact Int.ofNat_le.mp s

theorem bounded_basis {H : ℕ} (h : ∀ i j, (M i j).natAbs ≤ H) :
    ∃ k ≤ m, ∃ C : Z m k, Base M C ∧ ∀ i j, (C i j).natAbs ≤ m*H := by
  obtain ⟨k,u,C,q,b⟩ := rank_height h
  exact ⟨k,u,C,q,fun i j => (b i j).trans (Nat.mul_le_mul_right _ u)⟩

end WilliamsSSE.Paper.ImageBasis
end
