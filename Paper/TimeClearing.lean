import Paper.TimeCopies

/-! # Computing the modular clearing coefficients in polynomial time -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Williams.Restriction.Truncation Williams.Layer Residues Matrix Finset
variable {m l k : X → ℕ} {u w t : ∀ x, RingAt (n x)} {h : ∀ x, 0 < n x}
  {i : ∀ x, Fin (n x)} {P : X → Prop} {z : X → ℤ}

theorem Series.peel (p : Series Γ u) (q : Series Γ w) (d : Brief Γ n)
    (b : Index Γ i) (h : ∀ x, 0 < n x) :
    Series Γ fun x => peel (h x) (u x) (w x) (i x) := by
  have c := ((timeVar d).pow (b.brief d) d).copies q d (p.head b h)
  exact (c.inverse q d).mul (p.sub c d) d

theorem Series.rest (p : Series Γ u) (q : Series Γ w) (d : Brief Γ n)
    (b : Index Γ i) (h : ∀ x, 0 < n x) :
    Series Γ fun x => rest (h x) (u x) (w x) (i x).val := by
  refine Series.iterate (c:=fun x j => Fast.rest (h x) (u x) (w x) j)
    d (b.brief d) p ?_
  intro Y Δ v l f e t
  have r : ∀ y, l y < n (v y) := fun y => lt_trans (e y) (i (v y)).isLt
  have a : Index Δ (n:=fun y => n (v y)) fun y => ⟨l y,r y⟩ := f.can
  exact (t.peel (q.pull v) (d.pull v) a (fun y => h (v y))).congr
    fun y => by rw [Fast.rest.eq_2,dif_pos (r y)]

theorem Series.weight (p : Series Γ u) (q : Series Γ w) (d : Brief Γ n)
    (b : Index Γ i) (h : ∀ x, 0 < n x) :
    Can Γ fun x => weightAt (h x) (u x) (w x) (i x) := (p.rest q d b h).head b h

end WilliamsSSE.Paper.Fast
end
