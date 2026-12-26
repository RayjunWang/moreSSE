import Paper.JointAssemble

/-! # The number of marked partners is a product of component indices -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Joint
open Williams Williams.Components Williams.Action Matrix

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {g : I → ℕ} {h : J → ℕ} {d : K → ℕ} {n m l k : ℕ}
  {A P : Matrix I I ℕ} {B Q : Matrix J J ℕ} {C : Matrix K K ℕ}
  {H U : Matrix I J ℕ} {V Y : Matrix J I ℕ}
  {R : Matrix J K ℕ} {S : Matrix K J ℕ}
open Actions
variable {E F : Type}

variable {G : Fin m → Type}

theorem product_test (a : Filtered g g A) (z : Internal g A) (v : ∀ i, g i < m)
    (u : ∀ i : Fin m, Classifier (block g i i A) (G i)) (x y : Mark A) :
    Same x y ↔ (fun i => (u i).pay (part a x i)) = (fun i => (u i).pay (part a y i)) := by
  rw [fin_parts a z v]
  exact ⟨fun t => funext fun i => ((u i).test _ _).mp (t i),
    fun t i => ((u i).test _ _).mpr (congrFun t i)⟩

def classify [∀ i, Finite (G i)] (a : Filtered g g A)
    (z : Internal g A) (r : Recurrent A) (v : ∀ i, g i < m)
    (u : ∀ i : Fin m, Classifier (block g i i A) (G i)) :
    Classifier A ((i : Fin m) → G i) where
  pay x i := (u i).pay (part a x i)
  test := product_test a z v u
  onto := by
    obtain ⟨p,b⟩ := all_grades v u
    obtain ⟨q,t⟩ := extend_all a r p b
    exact enough _ (product_test a z v u) q t

theorem product_count (a : Filtered g g A) (z : Internal g A)
    (r : Recurrent A) (v : ∀ i, g i < m)
    (f : Fin m → ℕ) (u : ∀ i : Fin m, Count (block g i i A) (f i)) :
    Count A (∏ i, f i) := by
  have q := classify (G:=fun i => Fin (f i)) a z r v fun i => (u i).some
  have h := exact_count q
  rw [Nat.card_eq_fintype_card,Fintype.card_pi] at h
  simpa only [Fintype.card_fin] using h

theorem id_lag (A : Matrix I I ℕ) : Lag A A 1 1 0 := by
  constructor <;> simp

def initial (r : Recurrent A) : Mark A := tagged r (id_lag _)

theorem empty_count (t : IsEmpty I) : Count A 1 := by
  have a : Recurrent A := fun x => isEmptyElim x
  exact ⟨⟨fun _ => 0,fun x y => iff_of_true (same_empty t x y) rfl,fun i =>
    ⟨initial a,Subsingleton.elim _ _⟩⟩⟩

theorem count_unique (p : Count A m) (q : Count A n) : m = n := by
  have h {u v : ℕ} (x : Classifier A (Fin u)) (y : Classifier A (Fin v)) : u ≤ v := by
    choose f e using x.onto
    have b : Function.Injective (y.pay ∘ f) := fun {i j} z =>
      (e i).symm.trans (((x.test _ _).mp ((y.test _ _).mpr z)).trans (e j))
    simpa using Fintype.card_le_of_injective _ b
  exact le_antisymm (h p.some q.some) (h q.some p.some)

end WilliamsSSE.Paper.Joint
end
