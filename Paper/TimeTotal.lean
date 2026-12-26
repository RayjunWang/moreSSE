import Paper.TimeThrough

/-! # Polynomial time for the sign-gyration total of an integral bipartite step -/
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
open WilliamsSSE.Paper.Scan (Board recip good_start start through through_succ reward score total
  crossing legal Good good_through)
variable {F : ∀ x, Board (l x) (n x)} {j : ∀ x, Fin (l x)}
  {R : ∀ x, Pivot.Z (m x) (l x)} {S : ∀ x, Pivot.Z (l x) (m x)}

theorem Boards.score (p : Boards Γ F) (c : Brief Γ l)
    (d : Brief Γ n) (q : ∀ x, Good (h x) (F x) 0) :
    Colors Γ fun x => score (h x) (F x) := by
  apply Colors.sumFin c
  intro Y Δ v j b
  have u := c.pull v
  have r := d.pull v
  exact ((p.pull v).through b u r).reward b u r
    fun y => good_through (q (v y)) (j y).isLt.le

theorem Entries.total (p : Entries Γ R) (q : Entries Γ S) (a : Brief Γ m)
    (c : Brief Γ l) (d : Brief Γ n) (h : ∀ x, 0<n x) :
    Colors Γ fun x => total (h x) (R x) (S x) := by
  apply Colors.sumFin a
  intro Y Δ v k b
  have u := c.pull v
  have r := d.pull v
  exact (Boards.start (p.pull v) (q.pull v) (a.pull v) u r b).score u r
    fun y => good_start (h (v y)) _ _ _

end WilliamsSSE.Paper.Fast
end
