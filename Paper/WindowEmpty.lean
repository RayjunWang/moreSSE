import Paper.WindowProducts

/-! # Windows for an alphabet which may be empty -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Windows
open Williams Williams.Restriction Williams.Restriction.Windows
open scoped Classical

variable {α : Type} {ok : α → α → Prop} {start finish : α → Prop}
  {word : ℕ → ℕ → α} {D U E V : List ℕ} {m n s H d i j : ℕ}

/-- The none value is padding beyond a finite window. No edge can
touch it. This also handles graphs with no edges. -/
def edge (ok : α → α → Prop) (x y : Option α) : Prop :=
  ∃ a b, x = some a ∧ y = some b ∧ ok a b

def starts (start : α → Prop) (x : Option α) : Prop := ∃ a, x = some a ∧ start a

theorem real_letters {f : ℕ → Option α} (v : Valid (edge ok) n f)
    (h : starts start (f 0)) (bi : i < n) : ∃ a, f i = some a := by
  cases i with
  | zero =>
    obtain ⟨a,q,_⟩ := h
    exact ⟨a,q⟩
  | succ k =>
    obtain ⟨_,a,_,q,_⟩ := v k bi
    exact ⟨a,q⟩

theorem edge_some {a b : α} : edge ok (some a) (some b) ↔ ok a b := by
  simp [edge]

theorem starts_some {a : α} : starts start (some a) ↔ start a := by
  simp [starts]

theorem empty [IsEmpty α] {w : ℕ → ℕ → Option α}
    (c : Catalogue (edge ok) (starts start) n H w D U) : D ++ U = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro i hi
  obtain ⟨a,_,_⟩ := c.begins i hi
  exact isEmptyElim a

theorem phase (flip : ∀ a b, ok a b → (start a ↔ ¬ start b))
    {x y : Option α} (e : edge ok x y) :
    starts start x ↔ starts (fun a => ¬start a) y := by
  obtain ⟨a,b,rfl,rfl,h⟩ := e
  rw [starts_some,starts_some]
  exact flip a b h

theorem reverse_phase (flip : ∀ a b, ok a b → (start a ↔ ¬ start b))
    {x y : Option α} (e : edge ok x y) :
    starts (fun a => ¬start a) x ↔ starts start y := by
  obtain ⟨a,b,rfl,rfl,h⟩ := e
  rw [starts_some,starts_some,flip a b h,not_not]

end WilliamsSSE.Paper.Windows
end
