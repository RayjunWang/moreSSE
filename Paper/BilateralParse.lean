import Paper.BilateralFactor
import Paper.BilateralRename

/-!
# Reading paths in a product as alternating paths
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy
open scoped Classical
variable {I J K : Type}
variable [Fintype I] [Fintype J]

variable (R : Matrix I J ℕ) (S : Matrix J I ℕ)

omit [Fintype I] in
theorem pack_parse (e : Arcs (R*S)) : pack R S (parse R S e) = e := by
  obtain ⟨i,j,t⟩ := e
  exact congrArg (fun u => (⟨i,j,u⟩ : Arcs (R*S))) ((numbers R S i j).symm_apply_apply t)

omit [Fintype I] in
theorem parse_pack (z : PairArc R S) : parse R S (pack R S z) = z := by
  obtain ⟨⟨⟨i,k,a⟩,⟨k',j,b⟩⟩,h⟩ := z
  change k = k' at h
  subst k'
  change parse R S ⟨i,j,(numbers R S i j).symm ⟨k,a,b⟩⟩ = _
  exact congrArg (fun p : Σ k, Fin (R i k) × Fin (S k j) =>
    (⟨(⟨i,p.1,p.2.1⟩,⟨p.1,j,p.2.2⟩),rfl⟩ : PairArc R S))
    ((numbers R S i j).apply_symm_apply ⟨k,a,b⟩)

theorem parsed : BlockEquivalent (edgeGraph (R*S)) (twoStep R S) :=
  rename (G := edgeGraph (R*S)) (H := twoStep R S)
    ⟨parse R S,pack R S,pack_parse R S,parse_pack R S⟩ (fun _ _ => Iff.rfl)

end WilliamsSSE.Paper.Conjugacy
end
