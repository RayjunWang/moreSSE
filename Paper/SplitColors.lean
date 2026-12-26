import Paper.ShortVisits
import Paper.Anchored

/-! # A split respects all marks except a possible short target -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Decoration
open Williams Williams.Action Williams.Subdivision Williams.Rounding Williams.Rounding.Hub
open Matrix PowerSeries
variable {I J K L T W Y Λ Ψ : Type} {a b m n r N k d : ℕ}
  {A : Matrix I I ℕ} {B : Matrix J J ℕ} {F : Matrix T T ℕ}
  {C : Matrix I K ℕ} {D : Matrix J L ℕ} {G : Matrix T W ℕ}
  {U : Matrix L K S} {V : Matrix W L S}
  {p : I → Λ} {q : J → Λ} {t : T → Λ}

variable [Fintype I] [Fintype J] [Fintype L] [DecidableEq I] [DecidableEq J]

theorem Tracked.step (P : Matrix I J ℕ) (Q : Matrix J I ℕ)
    (l : P*Q=A) (r : Q*P=B) (t : FiniteM U)
    (e : Modulo B (constM (Q*C)) (constM D * U))
    (x : ∀ (d : ℕ) [NeZero d], d ≤ N → ∀ i j,
      (B^d) i i ≠ 0 → (A^d) j j ≠ 0 → 0 < Q i j → q i = p j) :
    Tracked N A B C D U p q := by
  refine ⟨t,?_⟩
  intro m n u v
  obtain ⟨w,a,y⟩ := Actual.step r l v u
  refine ⟨0,Q,w,a,?_,by simpa using e⟩
  exact fun d _ h z i => x _ h _ _ (site_closed z i) (site_closed _ i) (y d z i).1

theorem split_colors {p : I → Λ} {c : Λ} {E : Matrix I I ℕ}
    (A : Matrix I I ℕ) (C : Matrix I J ℕ) (B G : Matrix J I ℕ) (T : Matrix J J ℕ)
    (e : E*E=0) (h : Nil T) (w : ∀ n : ℕ, pulse E a (n+1) = C*T^n*G)
    (protect : N ≤ a ∨ ∀ i j, E i j ≠ 0 → p j = c) :
    let D := pulse E a 0
    let Q := fromBlocks A (hcat D C) (vcat A B) (fromBlocks D C G T)
    let U := fromBlocks (1 : Matrix I I ℕ) (0 : Matrix I J ℕ)
      (vcat (1 : Matrix I I ℕ) (0 : Matrix J I ℕ)) (vcat (0 : Matrix I J ℕ) (1 : Matrix J J ℕ))
    ∀ (d : ℕ) [NeZero d], d ≤ N → ∀ i j, (Q^d) i i ≠ 0 → 0 < U i j →
      paint p c (I ⊕ J) i = paint p c J j := by
  intro D Q U d _ hd i j y v
  rcases i with (i|i|i) <;> rcases j with j|j
  · by_cases u : i=j
    · subst i;rfl
    · simp [U,one_apply,u] at v
  · exact False.elim ((lt_irrefl 0) v)
  · change 0 < (1 : Matrix I I ℕ) i j at v
    have u : i=j := by by_contra t; simp [one_apply,t] at v
    subst j
    change c = p i
    by_contra z
    have t : d ≤ a ∨ ∀ l, E l i = 0 := by
      rcases protect with l|r
      · exact .inl (hd.trans l)
      · exact .inr fun l => by by_contra f;exact z (r l i f).symm
    apply no_copy y (split_nil e C G T h w) _ t
    intro u
    dsimp only [D]
    rw [split_row e C G T w,first,hv,Matrix.mul_zero,Matrix.mul_one,add_zero]
  · exact False.elim ((lt_irrefl 0) v)
  · exact False.elim ((lt_irrefl 0) v)
  · rfl

end WilliamsSSE.Paper.Decoration
end
