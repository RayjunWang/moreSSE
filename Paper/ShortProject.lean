import Paper.ShortAdvance

/-!
# The terminal projection is a renumbering
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ShortEdges
open Williams Williams.Components WilliamsSSE.Bridge WilliamsSSE.Signed WilliamsSSE.Paper
open Matrix Polynomial Periods Decoration
open scoped Fin.CommRing Fin.NatCast
variable {m n l d : ℕ} {A : Mat m m} {B : Mat n n} {g : Fin m → Fin n}
variable {t : ℕ} {C : Mat l l} {r : Fin l → ℕ}
variable {M : Type} [AddCommGroup M] [Module Z M]
  (a : Cover A C r t) (c : Fin l → M)

namespace Cover

def Projects (u : Moves C A) : Prop :=
  ∀ (d : ℕ) [NeZero d] (x : Point d C) (i : Fin d),
    let y := (u d).functor x
    a.loc (y.val i).1 = (x.val i).1 ∧
    a.key (y.val i).1 (y.val (i+1)).1 (y.val i).2 = (x.val i).2

def Lift : Prop :=
  ∃ u : Moves C A, Motion C A c (c ∘ a.loc) u ∧ a.Projects u

theorem terminal (s : ∀ i, r i ≤ t) : a.Lift c := by
  have z : Rows a.loc Always (C.submatrix a.loc id) C (fun _ _ u => u) := by
    constructor
    · exact fun _ _ _ _ h => h
    · intro i k j u b _ _ _ _ e h
      exact ⟨(a.first _ (s (a.loc k))).unique e rfl,h⟩
    · intro x j u h
      obtain ⟨i,rfl⟩ := (a.first x (s x)).exists
      exact ⟨i,u,trivial,rfl,h,rfl⟩
  have p : Copies a.loc Always A (C.submatrix a.loc id) := by
    intro i j u
    rw [a.eq i j (s _)]
    exact ⟨fun w => ⟨trivial,w⟩,fun w => w.2⟩
  obtain ⟨u,v,w⟩ := recorded z p (a := c ∘ a.loc) (b := c)
    (fun _ _ => rfl) (fun i k => False.elim (k trivial))
  refine ⟨u,v,fun d _ x i => ⟨(w d x i).1,?_⟩⟩
  rw [a.unchanged _ _ _ (s _)]
  exact (w d x i).2

end Cover

end WilliamsSSE.Paper.ShortEdges
end
