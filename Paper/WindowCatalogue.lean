import SSE

/-! # Building a finite catalogue of admissible windows -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Windows
open Williams Williams.Restriction Williams.Restriction.Windows
open scoped Classical

variable {α : Type} {ok : α → α → Prop} {start finish : α → Prop}
  {word : ℕ → ℕ → α} {D U E V : List ℕ} {m n s H d i j : ℕ}

theorem catalogue [Fintype α] (ok : α → α → Prop) (start : α → Prop)
    (hn : 0 < n) (H : ℕ) (word : ℕ → ℕ → α) (code : (Fin n → α) ↪ ℕ)
    (read : ∀ (f : Fin n → α) (i : Fin n), word (code f) i.val = f i) :
    ∃ D U, (D ++ U).Nodup ∧
      (∀ i ∈ D ++ U, ∃ f, code f = i) ∧ Catalogue ok start n H word D U := by
  let A := (Finset.univ.map code).filter fun i => Valid ok n (word i) ∧ start (word i 0)
  let X := A.filter fun i => ¬Short H n (word i)
  let Y := A.filter fun i => Short H n (word i)
  have original (i : ℕ) : i ∈ A ↔
      (∃ f, code f = i) ∧ Valid ok n (word i) ∧ start (word i 0) := by
    simp [A]
  have together (i : ℕ) : i ∈ X.toList ++ Y.toList ↔ i ∈ A := by
    simp only [List.mem_append,Finset.mem_toList,X,Y,Finset.mem_filter]
    tauto
  have dis : List.Disjoint X.toList Y.toList := by
    intro i hi hj
    exact (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2
      (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2
  have covers (i : ℕ) (hi : i ∈ X.toList ++ Y.toList) :=
    (original i).mp ((together i).mp hi)
  refine ⟨X.toList,Y.toList,List.nodup_append'.mpr
    ⟨X.nodup_toList,Y.nodup_toList,dis⟩,fun i hi => (covers i hi).1,?_⟩
  refine ⟨fun i hi => (covers i hi).2.1,fun i hi => (covers i hi).2.2,?_,?_,?_,?_⟩
  · intro f h b
    let w : Fin n → α := fun i => f i.val
    have g : Same n (word (code w)) f := fun i hi => read w ⟨i,hi⟩
    refine ⟨code w,(together _).mpr ((original _).mpr ⟨⟨w,rfl⟩,?_,?_⟩),g⟩
    · intro i hi
      rw [g i (by omega),g (i+1) hi]
      exact h i hi
    rw [g 0 hn]
    exact b
  · intro i hi j hj p
    obtain ⟨f,rfl⟩ := (covers i hi).1
    obtain ⟨g,rfl⟩ := (covers j hj).1
    exact congrArg code (funext fun r => (read f r).symm.trans
      ((p r.val r.isLt).trans (read g r)))
  · intro i h
    exact (Finset.mem_filter.mp (Finset.mem_toList.mp h)).2
  intro i h
  exact (Finset.mem_filter.mp (Finset.mem_toList.mp h)).2

end WilliamsSSE.Paper.Windows
end
