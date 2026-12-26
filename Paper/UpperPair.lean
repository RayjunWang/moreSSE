import Paper.UpperDisplay

/-! # Choosing triangular lifts of matrices and normalizers -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Upper
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Congruence Williams.Congruence.Slots Williams.Congruence.Character
open Williams.Restriction.Truncation WilliamsSSE.Bridge
open WilliamsSSE.Joint (even odd separate pack slots diagBlock)
variable {R S : Type} [CommRing R] [CommRing S] {i j k l : ℕ}
  {z y u v : St R}
open Matrix Finset
variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] {e : I ↪ ℕ} {d : J ↪ ℕ}
  {A : Matrix I I R} {B : Matrix J J R} {C : Matrix I J R}

omit [DecidableEq I] in
theorem preserves (h : Displays e z A) : Preserves e z A := by
  refine ⟨h.named,?_⟩
  intro x
  classical
  apply fill_eq
  · rw [h.named,show fill e x ∘ e=x from funext (fill_named x e)]
  intro i hi
  rw [h.other i hi,fill_other _ hi]

omit [DecidableEq I] in
theorem mix {B : Matrix I I R} (h : Preserves e z A) (t : Preserves e y B) :
    Preserves e (z*y) (A*B) := by
  constructor
  · intro f
    rw [map_mul,Equiv.Perm.mul_apply,h.rows,t.rows,mulVec_mulVec]
  intro x
  rw [map_mul,Equiv.Perm.mul_apply,t.columns,h.columns,mulVec_mulVec]

theorem factor (A : Matrix I I R) (B : Matrix J J R) (C : Matrix I J R)
    {D : Matrix J J R} (q : D*B=1) :
    fromBlocks 1 (C*D) 0 1 * diagBlock A B = fromBlocks A C 0 B := by
  rw [diagBlock,fromBlocks_multiply,Matrix.mul_assoc C D B,q]
  simp

theorem display (h : Displays e z A) (t : Displays d y B)
    {D : Matrix J J R} (q : D*B=1) (C : Matrix I J R) :
    ∃ u : St R, Displays (slots e d) u (fromBlocks A C 0 B) ∧ Over u (pack z y) := by
  obtain ⟨x,a,b⟩ := shear e d (C*D)
  have r := b.mul (Joint.displays h t)
  rw [factor _ _ _ q] at r
  exact ⟨_,r,x,z,y,a,rfl,rfl⟩

theorem normalizer (h : Preserves e z A) (t : Preserves d y B)
    {D : Matrix J J R} (q : D*B=1) (C : Matrix I J R) :
    ∃ u : St R, Preserves (slots e d) u (fromBlocks A C 0 B) ∧ Over u (pack z y) := by
  obtain ⟨x,a,b⟩ := shear e d (C*D)
  have r := mix (preserves b) (Joint.preserves h t)
  rw [factor _ _ _ q] at r
  exact ⟨_,r,x,z,y,a,rfl,rfl⟩

end WilliamsSSE.Paper.Upper
end
