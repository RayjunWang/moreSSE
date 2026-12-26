import Paper.Tracked

/-! # Elementary steps with synchronized vertex names -/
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

section
variable [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype T]
variable [DecidableEq J] [DecidableEq K]
variable {D₀ : Matrix J K ℕ} {G₀ : Matrix T K ℕ}

abbrev Preserved (N : ℕ) (A : Matrix I I ℕ) (B : Matrix J J ℕ)
    (C : Matrix I K ℕ) (D : Matrix J K ℕ) (p : I → Λ) (q : J → Λ) :=
  Tracked N A B C D 1 p q

theorem Preserved.rev [DecidableEq I] (h : Preserved N A B C D₀ p q) :
    Preserved N B A D₀ C q p := Tracked.back h .one (Matrix.one_mul 1)

theorem Preserved.chain [DecidableEq T] (h : Preserved N A B C D₀ p q)
    (g : Preserved N B F D₀ G₀ q t) :
    Preserved N A F C G₀ p t := by simpa only [Matrix.one_mul] using Tracked.join h g

theorem Preserved.inner (h : Preserved N A B C D₀ p q) [DecidableEq L] (P : Matrix K L ℕ) :
    Preserved N A B (C*P) (D₀*P) p q := Tracked.restrict h P P 1 .one (by simp)

theorem Preserved.step (P : Matrix I J ℕ) (Q : Matrix J I ℕ)
    (l : P*Q=A) (r : Q*P=B) (e : Q*C=D₀)
    (x : ∀ i j, 0 < Q i j → q i = p j) : Preserved N A B C D₀ p q := by
  refine ⟨.one,?_⟩
  intro m n u v
  obtain ⟨w,d,y⟩ := Actual.step r l v u
  refine ⟨0,Q,w,d,?_,.of_eq _ (by simp [e])⟩
  exact fun d _ _ z i => x _ _ (y d z i).1

theorem Preserved.step' [DecidableEq I] (P : Matrix I J ℕ) (Q : Matrix J I ℕ)
    (l : P*Q=A) (r : Q*P=B) (e : P*D₀=C)
    (x : ∀ i j, 0 < P i j → p i = q j) : Preserved N A B C D₀ p q :=
  (Preserved.step Q P r l e x).rev

theorem Preserved.skip [DecidableEq I] (N : ℕ) (A : Matrix I I ℕ) (C : Matrix I K ℕ) (p : I → Λ) :
    Preserved N A A C C p p := by
  apply Preserved.step A 1 (by simp) (by simp) (by simp)
  intro i j h
  by_cases e : i = j
  · exact congrArg _ e
  · simp [one_apply,e] at h

end

def paint (p : I → Λ) (c : Λ) (J : Type) : I ⊕ J → Λ := Sum.elim p (fun _ => c)

@[simp] theorem paint_left (p : I → Λ) (c : Λ) (i : I) :
    paint p c J (.inl i) = p i := rfl

@[simp] theorem paint_right (p : I → Λ) (c : Λ) (j : J) :
    paint p c J (.inr j) = c := rfl

end WilliamsSSE.Paper.Decoration
end
