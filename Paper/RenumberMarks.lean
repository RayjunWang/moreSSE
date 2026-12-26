import Paper.Names
import Paper.Arrow

/-! # Renaming a normalized graph with the labels in the correct direction -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Decoration
open Williams Williams.Rounding Williams.Crossing Matrix
open PowerSeries Rounding.Hub Phase Estimate Finset
open Subdivision Periods Orbits
variable {I J : Type} [Fintype I] [DecidableEq I] [DecidableEq J] [Fintype J]
variable {p : Matching I J} {n m k N j : ℕ} [NeZero j] {r R f : ℝ}
  {L : I → S} {d e : J → ℕ} {s : Estimate.Scale} {z w : S}
  {U V : HubMatrix I}
open scoped Fin.CommRing Fin.NatCast

open Action Bridge Williams.PositiveDelay
variable {M : Type} [AddCommGroup M] [Module Z M]
  {q : Board I} {z₀ : Z}

theorem rename_arrow (σ : Equiv.Perm I) (A : Matrix I I ℕ) (g : I → M)
    (α : Fin m ≃ I) (β : Fin n ≃ I) :
    ∃ u, Arrow A (A.submatrix σ σ) g (g ∘ σ) α β u ∧
      ∀ (d : ℕ) [NeZero d] (x : Point d (number A α)) (l : Fin d),
        site α x l = σ (site β ((u d).functor x) l) := by
  have l : permMatrix σ ℕ * (A.submatrix σ id) = A := by
    rw [permMatrix,submatrix_mul_equiv,one_mul];rfl
  have r : A.submatrix σ id * permMatrix σ ℕ = A.submatrix σ σ := by
    rw [permMatrix,← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,Matrix.mul_one]
  obtain ⟨u,w,y⟩ := Actual.step l r α β
  refine ⟨u,⟨_,_,w,by rw [perm_nat,cols_perm,pow_zero,one_smul]⟩,?_⟩
  intro d _ x i
  have h := (y d x i).1
  by_contra b
  simp [permMatrix,b] at h

theorem shift_arrow (a : Expansion (code (q.graph z₀))) (σ : Equiv.Perm I)
    (x : (Option I ⊕ a.R) → M) (α : Fin m ≃ Option I ⊕ a.R) (N : ℕ) :
    ∃ (b : Expansion (code ((renum q σ).graph z₀))) (y : Option I ⊕ b.R → M),
      coreNames y = coreNames x ∘ liftPerm σ ∧
      ∀ {n : ℕ} (β : Fin n ≃ Option I ⊕ b.R),
        ∃ u, Arrow a.graph b.graph x y α β u ∧
          Observes N (paint id none a.R) (paint (optPerm σ) none b.R) α β u := by
  have e : ∀ n, code ((renum q σ).graph z₀) n =
      (code (q.graph z₀) n).submatrix (optPerm σ) (optPerm σ) := by
    intro n;rw [change_graph,code_rename]
  let γ := Equiv.sumCongr (optPerm σ) (Equiv.refl a.R)
  refine ⟨reordered a (optPerm σ) e,x ∘ γ,?_,?_⟩
  · unfold coreNames
    rw [seeds_eq,seeds_eq]
    funext i
    rcases i with (i|⟨⟩) <;> rfl
  · rw [reorder_graph]
    intro n β
    obtain ⟨u,t,h⟩ := rename_arrow γ a.graph x α β
    refine ⟨u,t,?_⟩
    intro d _ _ z i
    rw [h]
    have eq (v : Option I ⊕ a.R) :
        paint id none a.R (γ v) = paint (optPerm σ) none a.R v := by cases v <;> rfl
    exact eq _

omit [Fintype I] [DecidableEq I] in
theorem renamed_site {K : Type} {σ : Equiv.Perm I} {x : Option I ⊕ K} {i : I}
    (h : some i = paint (optPerm σ) none K x) :
    x = .inl (some (σ.symm i)) := by
  rcases x with (_|j)|l
  · contradiction
  · have y : i = σ j := Option.some.inj h
    rw [y,Equiv.symm_apply_apply]
  · contradiction

end WilliamsSSE.Paper.Decoration
end
