import Paper.PrivateNames

/-! # Exactly the common paths remain in the retained catalogue -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Subdivision
open Williams Williams.Restriction Williams.Restriction.Windows Williams.Restriction.Chains
open scoped Classical

variable {V E : Type} {n K d i j : ℕ}

variable {G : Weighted V E} {p : E → Prop} {D U : List ℕ} {c : G.Trace n ↪ ℕ}

structure Parts (G : Weighted V E) (p : E → Prop) (K : ℕ) {n : ℕ}
    (c : G.Trace n ↪ ℕ) (D U : List ℕ) : Prop where
  nodup : (D ++ U).Nodup
  all : ∀ i, i ∈ D ++ U ↔ ∃ x, G.Legal p x ∧ c x = i
  kept : ∀ i, i ∈ U ↔ ∃ x, G.Legal (G.short K) x ∧ c x = i

theorem Parts.omitted (a : Parts G p K c D U) (hi : i ∈ D) :
    ∃ x, G.Legal p x ∧ c x = i ∧ ¬G.Legal (G.short K) x := by
  obtain ⟨x,h,e⟩ := (a.all i).mp (List.mem_append_left _ hi)
  exact ⟨x,h,e,fun b => (List.nodup_append'.mp a.nodup).2.2 hi ((a.kept i).mpr ⟨x,b,e⟩)⟩

variable [Fintype V] [Fintype E]

def paths (G : Weighted V E) (p : E → Prop) {n : ℕ}
    (c : G.Trace n ↪ ℕ) : Finset ℕ :=
  (Finset.univ.filter (G.Legal p)).map c

theorem mem_paths : i ∈ paths G p c ↔ ∃ x, G.Legal p x ∧ c x = i := by
  simp [paths]

theorem parts (c : G.Trace n ↪ ℕ) (h : ∀ e, G.short K e → p e) :
    ∃ D, Parts G p K c D (paths G (G.short K) c).toList := by
  let A := paths G p c
  let B := paths G (G.short K) c
  have sub : B ⊆ A := by
    intro i hi
    obtain ⟨x,u,e⟩ := mem_paths.mp hi
    exact mem_paths.mpr ⟨x,u.mono h,e⟩
  have dis : List.Disjoint (A \ B).toList B.toList := by
    intro i hi hj
    exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hi)).2 (Finset.mem_toList.mp hj)
  refine ⟨(A \ B).toList,List.nodup_append'.mpr
    ⟨(A \ B).nodup_toList,B.nodup_toList,dis⟩,?_,?_⟩
  · intro i
    rw [← mem_paths]
    change i ∈ (A \ B).toList ++ B.toList ↔ i ∈ A
    rw [List.mem_append,Finset.mem_toList,Finset.mem_sdiff,Finset.mem_toList]
    exact ⟨fun a => a.elim And.left (fun z => sub z),fun a => (Classical.em (i ∈ B)).elim Or.inr fun b => Or.inl ⟨a,b⟩⟩
  intro i
  rw [Finset.mem_toList,mem_paths]

end WilliamsSSE.Paper.Subdivision
end
