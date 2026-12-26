import Paper.TimeBoundedColumns

/-! # Polynomially many Euclidean and column-loop iterations -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Finset ColumnBasis
variable {m r k D : X → ℕ}
  {C : ∀ x, Wide (r x) (m x)} {B : ∀ x, Pivot.Z (r x) (m x)}
  {p : ∀ x, Fin (r x)} {v : ∀ x, Fin (r x+m x)}

theorem Entries.clear (a : Entries Γ C) (d : Can Γ D) (s : Brief Γ r) (t : Brief Γ m)
    (u : Index Γ p) (b : Index Γ v) (h : ∀ x, Live (D x) (p x) (C x))
    (e : ∀ x, (p x).val < (v x).val) :
    Entries Γ fun x => ColumnBasis.clear (D x) (C x) (p x) (v x) (D x).size := by
  refine Entries.iterate (w:=fun x l => ColumnBasis.clear (D x) (C x) (p x) (v x) l)
    d.sizeBrief s (s.add t) a d.length (fun x l _ => ((h x).clear (e x) l).box.small) ?_
  intro Y Δ w l _ _ g
  have q := d.pull w
  have i := u.pull w
  have j := b.pull w
  exact (g.tick q i j).tick q i j

theorem Entries.turnTo (a : Entries Γ C) (d : Can Γ D) (s : Brief Γ r) (t : Brief Γ m)
    (u : Index Γ p) (b : Index Γ v) (h : ∀ x, Live (D x) (p x) (C x)) :
    Entries Γ fun x => ColumnBasis.turnTo (D x) (C x) (p x) (v x) := by
  apply Entries.branch (u.can.lt b.can)
  · let w := Query.incl Γ (fun x => (p x).val < (v x).val)
    exact ((a.pull w).clear (d.pull w) (s.pull w) (t.pull w)
      (u.pull w) (b.pull w) (fun y => h (w y)) (fun y => y.property)).congr
      fun y => by rw [ColumnBasis.turnTo,if_pos y.property];rfl
  · exact (a.pull (Query.incl _ _)).congr
      fun y => by rw [ColumnBasis.turnTo,if_neg y.property];rfl

theorem Entries.rowLoop (a : Entries Γ C) (d : Can Γ D) (s : Brief Γ r) (t : Brief Γ m)
    (u : Index Γ p) (h : ∀ x, Live (D x) (p x) (C x)) :
    Entries Γ fun x => ColumnBasis.row (D x) (C x) (p x) (r x+m x) := by
  have q := s.add t
  refine Entries.iterate (w:=fun x l => ColumnBasis.row (D x) (C x) (p x) l) q s q a d.length
    (fun x _ e => (row_ok (h x) e).1.box.small) ?_
  intro Y Δ w l b e g
  have j : Index Δ (n:=fun y => r (w y)+m (w y)) (fun y => ⟨l y,e y⟩) := b.can
  exact (g.turnTo (d.pull w) (s.pull w) (t.pull w) (u.pull w) j
    (fun y => (row_ok (h (w y)) (e y).le).1)).congr
    fun y => by rw [ColumnBasis.row.eq_2,dif_pos (e y)]

end WilliamsSSE.Paper.Fast
end
