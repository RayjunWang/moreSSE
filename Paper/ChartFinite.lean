import Paper.ChartRecovery

/-!
# An intrinsic characterization of finite charts
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Cuts.FiniteChart
open Williams.Subdivision Matrix Finset
variable {I J K : Type} {u v a b i j n : ℕ}

/-- The return sequence is fixed at every length. The entrance and exit
sequences may change at finitely many lengths. -/
def Agrees (P R : Chart I J) : Prop :=
  R.F = P.F ∧ R.graph = P.graph ∧
    ∃ a b, (∀ i ≥ a, R.enter i = P.enter i) ∧ (∀ j ≥ b, R.leave j = P.leave j)

theorem transfer {P R : Chart I J} [Fintype J] (e : Agrees P R) (p : Tails R u v) :
    ∃ d, Tails P d d := by
  obtain ⟨f,c,a,b,g,h⟩ := e
  let d := a+b+u+v
  refine ⟨d,?_,?_,?_⟩
  · intro i hi
    have l := p.left i (by unfold d at hi; omega)
    rwa [g _ (by unfold d at hi; omega : i+1 ≥ a),
      g _ (by unfold d at hi; omega : i ≥ a),c] at l
  · intro j hj
    have l := p.right j (by unfold d at hj; omega)
    rwa [h _ (by unfold d at hj; omega : j+1 ≥ b),
      h _ (by unfold d at hj; omega : j ≥ b),c] at l
  intro i hi j hj
  have l := p.through i (by unfold d at hi; omega) j (by unfold d at hj; omega)
  rwa [f,g _ (by unfold d at hi; omega : i ≥ a),
    h _ (by unfold d at hj; omega : j ≥ b)] at l

theorem existence_iff [Fintype J] [DecidableEq J] (P : Chart I J) :
    (∃ u v, Tails P u v) ↔
      ∃ (Q : ℕ → Matrix I I ℕ) (A : ℕ → Matrix I J ℕ) (B : ℕ → Matrix J I ℕ),
        FiniteList Q ∧ FiniteList A ∧ FiniteList B ∧ Agrees P (expand Q A B P.graph) := by
  constructor
  · rintro ⟨u,v,h⟩
    refine ⟨direct P u v,atTime u (P.enter u),atTime v (P.leave v),?_,
      timed _ _,timed _ _,(recover_all h).1,rfl,u,v,
      fun _ e => recover_enter h e,fun _ e => recover_leave h e⟩
    exact ⟨u+v+1,fun _ e => if_neg (by omega)⟩
  rintro ⟨Q,A,B,q,a,b,e⟩
  obtain ⟨d,h⟩ := finite a b q P.graph
  obtain ⟨w,g⟩ := transfer e h
  exact ⟨w,w,g⟩

end WilliamsSSE.Paper.Cuts.FiniteChart
end
