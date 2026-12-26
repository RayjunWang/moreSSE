import Paper.CornerSmallFactors

/-!
# The forward product and the reverse product of the inverses
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order Module
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f z : E} {π : E →+* F} {h m k : ℕ}

theorem Pieces.list {A : Fraction e e → Prop} {B : Fraction e f → Prop}
    {x : Fraction e f} (w : Pieces A B m x) :
    ∃ (l : List (Fraction e e)) (y : Fraction e f),
      l.length = m ∧ (∀ p ∈ l, A p) ∧ B y ∧
      x.forward = (l.map fun p => p.forward).prod * y.forward ∧
      x.back = y.back * (l.reverse.map fun p => p.back).prod := by
  induction w with
  | @last p j =>
    exact ⟨[],p,rfl,by simp,j,(one_mul _).symm,(mul_one _).symm⟩
  | @first p q k j w ih =>
    obtain ⟨l,y,h,t,u,b,c⟩ := ih
    refine ⟨p :: l,y,by simp [h],?_,u,?_,?_⟩
    · intro s hs
      rcases List.mem_cons.mp hs with rfl|z
      · exact j
      exact t _ z
    · change p.forward * q.forward = _
      rw [b,List.map_cons,List.prod_cons,mul_assoc]
    · change q.back * p.back = _
      simp [c,mul_assoc]

/-- No bound on the initial denominator is required for factoring. -/
theorem Pair.clears (a : z ∈ Λ) (y : Pair Λ z e f) :
    ∃ k, Cleared Λ z k y.forward y.back := by
  obtain ⟨t,p⟩ := y.start
  obtain ⟨s,q⟩ := y.finish
  exact ⟨max t s,At.mono a p (le_max_left _ _),At.mono a q (le_max_right _ _)⟩

end WilliamsSSE.Paper.Corner
end
