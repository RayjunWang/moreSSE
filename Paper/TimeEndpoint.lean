import Paper.TimeTorus

/-! # Endpoint corrections without expanded lists of Euler factors -/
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
open Transport Williams.PositiveDelay
open WilliamsSSE.Signed (Mat)
variable {E : ∀ x, Mat (m x) (m x)} {u₁ u₂ : ∀ x, Fin (m x)}

theorem Entries.pairSum (p : Entries Γ fun x => ints (E x))
    (a : Brief Γ m) (d : Brief Γ n) (r : Index Γ u₁) (s : Index Γ u₂)
    (h : ∀ x, 0<n x) :
    Colors Γ fun x => pairSum (h x) (multiplicity (n x) (E x) (u₁ x))
      (multiplicity (n x) (E x) (u₂ x)) := by
  simp only [pair_formula]
  apply Colors.sumFin d
  intro Y Δ v i b
  apply Colors.sumFin (d.pull v)
  intro Z Θ w j c
  let t := v.comp w
  have z := d.pull t
  have g := a.pull t
  have u := (p.pull t).approx g z (r.pull t) (b.pull w)
  have l := (p.pull t).approx g z (s.pull t) c
  exact Colors.ite ((c.can.add (.lit 1)).lt ((b.pull w).can.add (.lit 1)))
    ((Colors.torusPair z (b.pull w) c (fun y => h (t y))).scale (u.mul l)) .zero

theorem Entries.endpoint (p : Entries Γ fun x => ints (E x))
    (a : Brief Γ m) (d : Brief Γ n) (h : ∀ x, 0<n x) :
    Colors Γ fun x => endpoint (h x) (E x) := by
  apply Colors.neg
  apply Colors.sumFin a
  intro Y Δ v i b
  apply Colors.sumFin (a.pull v)
  intro Z Θ w j c
  let t := v.comp w
  exact Colors.ite (c.lt (b.pull w))
    ((p.pull t).pairSum (a.pull t) (d.pull t) (b.pull w) c (fun y => h (t y))) .zero

end WilliamsSSE.Paper.Fast
end
