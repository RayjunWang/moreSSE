import Paper.Coordinates

/-! # Finite support for the projection of a Steinberg word over any base change -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Transfer
open Williams Williams.Restriction Williams.Restriction.Stable Williams.Congruence
open Williams.Congruence.Slots Matrix
universe u
variable {R S : Type*} [CommRing R] [CommRing S]
  {n : Type u} [Fintype n] [DecidableEq n] {l : n ↪ ℕ}
  {z w : St R} {A B : Matrix n n R} {W : St S}

def Compatible (φ : R →+* S) (z : St R) (D : Finset ℕ) : Prop :=
  ∀ {n : Type u} [Fintype n] [DecidableEq n] (l : n ↪ ℕ), (∀ i ∈ D, ∃ a, l a=i) →
    ∃ A, Displays l z A ∧ Depth.Word 1 A ∧ Displays l (push φ z) (φ.mapMatrix A)

theorem supports (φ : R →+* S) (z : St R) : ∃ D, Compatible.{u} φ z D := by
  obtain ⟨_,h⟩ := word z
  induction h with
  | one =>
    refine ⟨∅,?_⟩
    intro n _ _ l _
    rw [map_one]
    refine ⟨1, .one l,.empty,?_⟩
    rw [map_one]
    exact .one l
  | @root i j ij a =>
    refine ⟨{i,j},?_⟩
    intro n _ _ l hl
    obtain ⟨x,rfl⟩ := hl i (by simp)
    obtain ⟨y,rfl⟩ := hl j (by simp)
    have ne : x ≠ y := fun e => ij (congrArg l e)
    change ∃ A, Displays l (root (l x) (l y) a) A ∧ Depth.Word 1 A ∧
      Displays l (push φ (root (l x) (l y) a)) (φ.mapMatrix A)
    refine ⟨_,.elementary _ ne a,?_,?_⟩
    · simpa only [one_mul] using (Depth.Word.step (s:=(1:R)) x y ne a)
    have q : φ.mapMatrix (Matrix.single x y a) = Matrix.single x y (φ a) := by
      ext i j
      change φ (Matrix.single x y a i j) = _
      simp [Matrix.single_apply,apply_ite φ]
    rw [push_root,map_add,map_one,q]
    exact .elementary _ ne _
  | mul _ _ ih gh =>
    obtain ⟨D,h⟩ := ih
    obtain ⟨E,g⟩ := gh
    refine ⟨D ∪ E,?_⟩
    intro n _ _ l hl
    obtain ⟨A,ha,da,pa⟩ := h l (fun i hi => hl i (by simp [hi]))
    obtain ⟨B,hb,db,pb⟩ := g l (fun i hi => hl i (by simp [hi]))
    refine ⟨_,ha.mul hb,da.join db,?_⟩
    rw [map_mul,map_mul]
    exact pa.mul pb

end WilliamsSSE.Paper.Transfer
end
