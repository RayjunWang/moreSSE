import Paper.AffineIrreducible

/-! # The component underlying an integer grade is independent of its numbering -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.AffineLabels
open Williams Williams.Components Matrix Stationary _root_.WilliamsSSE.Paper.Joint
open WilliamsSSE.Signed (Mat)
variable {I J D : Type} [Fintype I] [Fintype J] [Fintype D]
    [DecidableEq I] [DecidableEq J] [DecidableEq D] {m n p k d q N K i j : ℕ}
    {A : Matrix I I ℕ} {B : Matrix J J ℕ} {C : Matrix D D ℕ}
    {U : Matrix I J ℕ} {V : Matrix J I ℕ} {R : Matrix J D ℕ} {S : Matrix D J ℕ}
    {g : I → ℕ} {h : J → ℕ}

theorem same_cell {u : I → ℕ} (a : Filtered g g A) (b : Filtered u u A)
    (s : Internal g A) (t : Internal u A) (x y : I) : g x=g y ↔ u x=u y := by
  constructor
  · intro e
    obtain ⟨k,h⟩ := s x y e
    obtain ⟨l,w⟩ := s y x e.symm
    exact le_antisymm (b.pow k _ _ h) (b.pow l _ _ w)
  intro e
  obtain ⟨k,h⟩ := t x y e
  obtain ⟨l,w⟩ := t y x e.symm
  exact le_antisymm (a.pow k _ _ h) (a.pow l _ _ w)

theorem match_cell {P Q : Matrix I I ℕ} (a : Filtered g g A) (s : Internal g A)
    (r : Recurrent A) (w : Lag A A P Q k) (i : ℕ) (e : ∃ x, g x=i) :
    ∃ y, ∀ z, advance g P z=i ↔ g z=g y := by
  obtain ⟨b,t⟩ := w.order a
  have u := advancing g P
  have v := w.move_internal a u t s r
  obtain ⟨y,h⟩ := (w.correspondence a u t r r b i).mp e
  exact ⟨y,fun z => (h ▸ same_cell b a v s z y)⟩

theorem advance_cell {u : I → ℕ} (a : Filtered g g A) (b : Filtered u u A)
    (e : ∀ z, g z=i ↔ u z=j) (x : Mark A) (z : x.target) :
    advance g x.U z=i ↔ advance u x.U z=j := by
  obtain ⟨y,n,v,w⟩ := x.lag.flip.mate x.live z
  have f (t : I → ℕ) (r : Filtered t t A) : advance t x.U z=t y :=
    le_antisymm ((x.lag.order r).2 _ _ v) (((r.pow n).mul (advancing t x.U)) _ _ w)
  rw [f g a,f u b,e]

end WilliamsSSE.Paper.AffineLabels
end
