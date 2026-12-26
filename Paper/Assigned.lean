import Paper.RenumberMarks
import Paper.SwitchArrow

/-! # A phase adjustment with an arbitrary final numbering -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Decoration
open Williams Williams.Rounding Williams.Crossing Matrix Phase
open Williams.Subdivision Williams.Action Williams.Rounding.Hub Bridge
open Williams.PositiveDelay
variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {M : Type} [AddCommGroup M] [Module Z M]
  {q q' : Board I} {z : Z} {P Q : Matrix I I Z}
  {s : Estimate.Scale} {h r R f : ℝ} {k m n : ℕ} {w : S} {L : I → S}
  {g : Slots I → M} {σ : Equiv.Perm I}
open Equiv Detection Williams.Restriction.Truncation Estimate
variable {L₀ : I → Z} {v : Slots I → M} {p : Matching I J} {d e : J → ℕ}
  [Fintype K] [DecidableEq K] {A : Matrix K K ℕ} {u : K → M}
  {H : Matrix I I S} {α β : I → ℤ} {δ ε : I → ℕ} {N : ℕ}
  {o : Endpoint s r R f k z w L₀ A u}

open scoped Fin.CommRing Fin.NatCast

def Sends (N : ℕ) (δ : I → ℕ) (π : I → I)
    (o o' : Endpoint s r R f k z w L₀ A u) (γ : Fin m ≃ Option I ⊕ o.b.R) :=
  ∀ {n : ℕ} (η : Fin n ≃ Option I ⊕ o'.b.R),
    ∃ t, Arrow o.b.graph o'.b.graph o.x o'.x γ η t ∧
      Carries N (series ∘ L₀) δ π o.b o'.b γ η t

theorem assigned (o : Endpoint s r R f k z w L₀ A u)
    (γ : Fin m ≃ Option I ⊕ o.b.R) (early : N < k)
    (src : ∀ j, δ (p.src j) = d j) (rest : ∀ i, (∀ j, i ≠ p.src j) → δ i = 0)
    (init : Model (turn (ints A)) u)
    (h : Cut p (series ∘ L₀) d e) (pole : HubPole r R f (series z) w)
    (hi : 0 < k) (vr : Radii s r R k) (n : (Fintype.card I:ℝ) ≤ s.L)
    (t : Estimate.Profile s r R k 7 15 α β H
      (leading f r o.q.entrance) (leading f r o.q.exit))
    (l : Zones α) (m : Zones β) (i : Separated p α) (j : Separated p β)
    (eqn : schur w o.q.D o.q.entrance o.q.exit = start (series ∘ L₀)-H)
    (a : (L₀ ∘ p.switch) ∘ σ = L₀) (y : Depth.Word 1 (permMatrix σ Z)) :
    ∃ (o' : Endpoint s r R f k z w L₀ A u)
      (p₀ : Linked k (refMat L₀ z) (o'.q.matrix z) (o.q.matrix z) o'.labels o.labels),
        p₀.first = refMove (p.undo d e Polynomial.X) σ ∧
        Sends N δ (σ.symm ∘ p.switch) o o' γ := by
  obtain ⟨q',⟨g⟩,tr,v⟩ := switch_integral early h pole o.ready.graph o.ready.enter o.ready.leave
    hi vr n t l m i j eqn (fun _ => polynomial _)
  have pr := g.primitive (by rw [det_transpose,p.shift_det]) o.primitive
  obtain ⟨b⟩ := expand (code_finite g.source)
  let ν := (Fintype.equivFin (Option I ⊕ b.R)).symm
  obtain ⟨x,t₀,r,c,moves⟩ :=
    switch_arrow h src rest early o.ready g pr tr o.b b (o.route.model init) γ ν
  obtain ⟨b',x',s',sh⟩ := shift_arrow b σ x ν N
  obtain ⟨_,r',_⟩ := sh (Fintype.equivFin _).symm
  have v' := ready_rename v σ
  rw [show ((series ∘ L₀) ∘ p.switch) ∘ σ = series ∘ L₀ from
    congrArg (fun x => series ∘ x) a] at v'
  refine ⟨⟨renum q' σ,b',x',v',primitive_rename pr σ,(o.route.join r.route).join r'.route⟩,?_⟩
  obtain ⟨l₀,t₁⟩ := Phase.tracking (g:=coreNames o.x) (v:=coreNames x') g (p.undo_word _ _ _) (transpose_word (p.word _ _ _)) y (h.low a z)
    (by rw [← c,← s'])
  refine ⟨l₀,t₁,?_⟩
  intro a η
  obtain ⟨t₂,s₂,v₂⟩ := sh η
  refine ⟨_,r.join s₂,?_⟩
  intro j _ y i hit
  obtain ⟨l,x₀,x₁⟩ := moves j y i hit
  refine ⟨l,x₀,?_⟩
  have e₀ := v₂ j y ((t₀ j).functor l.val) (δ i)
  rw [x₁,paint_left,id_eq] at e₀
  exact renamed_site e₀

end WilliamsSSE.Paper.Decoration
end
