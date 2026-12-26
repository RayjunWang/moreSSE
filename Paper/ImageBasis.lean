import Paper.ImageRepresent

/-! # Existence and right cancellation for bounded image bases -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ImageBasis
open Matrix Module WilliamsSSE.Lattice WilliamsSSE.Paper.Prescription
open WilliamsSSE.Paper.Pivot (Z Small)
variable {m n k a b r t d l : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    {M : Matrix (Fin m) J ℤ} {C : Z m k}

theorem basis (h : Width M t) : ∃ k ≤ m, ∃ C : Z m k, Base M C ∧ Small (m+t) C := by
  obtain ⟨k,e,c,w,p⟩ := little h
  have v (j : Fin k) : ∃ x, rat (M *ᵥ x) = (c j).val := w.1 j
  choose f z using v
  let C : Z m k := Matrix.of fun i j => (M *ᵥ f j) i
  have t' : Presents c C := z
  refine ⟨k,e,C,t'.generates w,fun i j => ?_⟩
  have v' := p i j
  rw [← t' j] at v'
  change |(C i j:ℚ)| ≤ _ at v'
  have s : |C i j| ≤ ((2^(m+t):ℕ):ℤ) := by exact_mod_cast v'
  rw [← Int.natCast_natAbs] at s
  exact Int.ofNat_le.mp s

omit [DecidableEq J] in
theorem Base.cancel {I : Type} {U V : Matrix (Fin k) I ℤ}
    (w : Base M C) (e : C*U=C*V) : U=V := by
  ext i j
  have p : C *ᵥ U.col j = C *ᵥ V.col j := congrArg (fun T => T.col j) e
  exact congrFun (w.independent p) i

end WilliamsSSE.Paper.ImageBasis
end
