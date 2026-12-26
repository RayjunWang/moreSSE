import Paper.Colored

/-! # Removing temporary vertices without changing the periodic names -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Decoration
open Williams Williams.Action Williams.Subdivision Williams.Rounding Williams.Rounding.Hub
open Matrix Sum PowerSeries
variable {I J K L T W Λ Ψ : Type} {a b m n r N k d l : ℕ}
variable [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq K]
local notation "M" => Matrix I I ℕ
variable {F G H : ℕ → Matrix I I ℕ} {E : Matrix I I ℕ}

open Blocks

theorem extend_keeps {G : ℕ → Matrix J J ℕ} (R : Matrix J I ℕ) (T : Matrix I J ℕ)
    (p : T*R=1) (g : ∀ n, G n=R*F n*T) (x : Expansion F)
    {o : I → Λ} {q : J → Λ} (c : Λ) (rel : ∀ i j, 0 < R j i → q j = o i) :
    Preserved N x.graph (extend R T g x).graph (first I x.R) (first J x.R*R)
      (paint o c x.R) (paint q c x.R) := by
  let U := fromBlocks R (0 : Matrix J x.R ℕ) (0 : Matrix x.R I ℕ) (1 : Matrix x.R x.R ℕ)
  let V := fromBlocks T (0 : Matrix I x.R ℕ) (0 : Matrix x.R J ℕ) (1 : Matrix x.R x.R ℕ)
  have e : V*U=1 := by simp [V,U,fromBlocks_multiply,p,fromBlocks_one]
  apply Preserved.step (x.graph*V) U
  · rw [Matrix.mul_assoc,e,Matrix.mul_one]
  · simp [U,V,Expansion.graph,extend,fromBlocks_multiply,g,Matrix.mul_assoc]
  · simp [U,first,blocks_vcat,v_mul]
  · rintro (i|i) (j|j) h
    · exact rel j i h
    · exact False.elim ((lt_irrefl 0) h)
    · exact False.elim ((lt_irrefl 0) h)
    · rfl

def padded : Option (I ⊕ I) → Option I
  | some (.inl i) => some i
  | _ => none

omit [Fintype I] in
theorem pad_mark (i : Option I) (j : Option (I ⊕ I))
    (h : 0 < (inc embed)ᵀ j i) : padded j = id i := by
  have e : embed i = j := by
    by_contra u
    simp [inc,u] at h
  subst j
  cases i <;> rfl



theorem cut_action {P : Matrix I I S} {F G : ℕ → Matrix (Option (I ⊕ I)) (Option (I ⊕ I)) ℕ}
    (h : Anchored N padded none F G (marks (I ⊕ I)) (both P 1)) :
    Anchored N padded none F G ((inc embed)ᵀ*marks I) P := by
  have p : FiniteM P := by
    obtain ⟨x,y,z⟩ := h
    exact fun i j => z.1 (inl i) (inl j)
  rw [← first_marks]
  exact h.select (first I I) _ p (first_both _)

variable {r b : ℝ} {A : Matrix I I S} {w : S} {x y x' y' : I → S}
variable {P Q : (Matrix I I S)ˣ}

theorem real_to_action (safe : N < k)
    {t : Tuning r k (Fintype.card I) (accuracy r k (Fintype.card I))}
    {U V : ℝ → (Matrix I I S)ˣ} (p : StartPath t A U V P Q) (hn : 3 ≤ Fintype.card I)
    (small : r^(2*(2*k)) ≤ t.margin) (h : Strong r A x y) (ha : 0 < b)
    (ini : Valid (board w A (b • x) (b • y)))
    (fin : Valid (board w (P.val*A*(Q⁻¹).val) x' y'))
    (h₁ : Slow k (b • x)) (h₂ : Slow k (b • y)) (h₃ : Slow k x') (h₄ : Slow k y')
    (e : Same (P.val *ᵥ (b • x)) x') (f : Same ((b • y) ᵥ* (Q⁻¹).val) y') :
    Anchored N id none (code (board w A (b • x) (b • y)))
      (code (board w (P.val*A*(Q⁻¹).val) x' y')) (marks I) P.val := by
  have g := real_to_graph p hn small h ha ini fin h₁ h₂ h₃ h₄ e f
  obtain ⟨l⟩ := nonempty_code ini
  obtain ⟨m⟩ := nonempty_code fin
  have a := (extend_keeps _ _ (inc_pair _ embed_inj) (padded_code ini) l none pad_mark (N := N)).inner (marks I)
  have z := (extend_keeps _ _ (inc_pair _ embed_inj) (padded_code fin) m none pad_mark (N := N)).inner (marks I)
  erw [Matrix.mul_assoc _ _ (marks I)] at a z
  refine ⟨l,m,?_⟩
  have h' := cut_action (Colored.high (o := padded) safe g).left.1
  have u := Tracked.join a (h'.realize (extend _ _ (padded_code ini) l) (extend _ _ (padded_code fin) m))
  simpa only [Matrix.one_mul,Matrix.mul_one] using u.join z.rev


end WilliamsSSE.Paper.Decoration
end
