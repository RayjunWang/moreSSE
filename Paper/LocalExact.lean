import Paper.LocalPull

/-! # The finite graph realizes precisely the localized isomorphisms -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Local
open Matrix Module WilliamsSSE.Lattice Forms
variable {ι : Type} {n K N H d δ k : ℕ}
  {X Y Z : Tuple ι n} {w : ι → ℤ} {A B : Forms.Square n}
variable {V : Type} [AddCommGroup V] [Module ℚ V]
  {L M J : AddSubgroup V} {T : ι → Endo V} {S : Endo V}
  {C R : ℚ} {a : Gauge V} {b c e : Basis (Fin n) ℚ V}
variable {P Q U W : Mat n}

variable [Fintype ι]

def Captured (w : ι → ℤ) (d K : ℕ) (X : Tuple ι n) : Prop :=
  ∀ {Y : Tuple ι n} {H : ℕ}, Vertex H X → Vertex H Y →
    ∀ {P Q : Mat n}, Iso w X Y P Q ↔ Travel w d (total n K d H) X Y P Q

theorem Control.captured [FiniteDimensional ℚ V] (p : Control T S w d C K)
    (h : Represents T b X) : Captured w d K X := by
  intro Y H u v P Q
  refine ⟨fun z => ?_,Travel.iso⟩
  obtain ⟨c,q,rfl,rfl⟩ := pull h z.toArrow
  have m : Fits T (lattice b) H b := ⟨integral _,by rwa [h.eq]⟩
  have l : Fits T (lattice c) H c := ⟨integral _,by rwa [q.eq]⟩
  rw [← h.eq,← q.eq] at z ⊢
  exact p.compare h.stable q.stable m l z

theorem cleared (h : Captured w d K X) (p : Vertex H X) (q : Vertex H Y) :
    Iso w X Y P Q ↔ Travel w d (total n K d H) X Y P Q := h p q

end WilliamsSSE.Paper.Local
end
