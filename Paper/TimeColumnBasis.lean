import Paper.TimeColumnLoop

/-! # Uniform polynomial time for an integer basis of an arbitrary column image -/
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

theorem Entries.triangular (a : Entries Γ B) (d : Can Γ D) (s : Brief Γ r) (t : Brief Γ m)
    (h : ∀ x, 0<D x) :
    Entries Γ fun x => ColumnBasis.triangular (D x) (B x) := by
  have e : Entries Γ fun x => stages (D x) (B x) (r x) := by
    refine Entries.iterate (w:=fun x l => stages (D x) (B x) l) s s (s.add t)
      (a.initial s d) d.length (fun x _ w => (stages_ok (h x) (B x) w).1.box.small) ?_
    intro Y Δ v l b q g
    have i : Index Δ (n:=fun y => r (v y)) (fun y => ⟨l y,q y⟩) := b.can
    exact (g.rowLoop (d.pull v) (s.pull v) (t.pull v) i
      fun y => (stages_ok (h (v y)) _ (q y).le).1.live (h (v y))).congr
        fun y => by rw [stages.eq_2,dif_pos (q y)]
  intro Y Δ v i j b c
  have w : Index Δ (fun y => slot (m (v y)) (j y)) := c.can
  exact e v b w

theorem Entries.basis (a : Entries Γ B) (s : Brief Γ r) (t : Brief Γ m) :
    Entries Γ fun x => ColumnBasis.basis (B x) := by
  have w := a.select s t
  have h := w.block a
  have u := w.length
  have d : Signed Γ fun x => divisor (B x) := h.det u
  have e : Entries Γ fun x => project (B x) := by
    intro Y Δ v i j b c
    exact a v (w.rows v b) c
  have f : Entries Γ fun x => (B x).submatrix id (Pivot.select (B x)).cols := by
    intro Y Δ v i j b c
    exact a v b (w.cols v c)
  have q := e.triangular d.abs u t (fun x => Int.natAbs_pos.mpr (divisor_ne _))
  exact ((f.mul (h.adj u) u).mul q u).divide d

end WilliamsSSE.Paper.Fast
end
