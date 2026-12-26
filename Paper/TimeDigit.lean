import Paper.TimeColorSum

/-! # Polynomial-time calculation of relative symbol coordinates -/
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
open scoped Fin.CommRing Fin.NatCast

theorem Colors.unitTurn {N : X → ℕ} (p : Can Γ f) :
    Colors Γ fun x => SG.rotation (N x) (f x+1) 1 := by
  have h : Index Γ (n:=fun x => f x+1) fun _ => 1 := by
    exact ((Can.lit 1).mod (p.add (.lit 1))).congr fun x => by
      have e := Fin.val_natCast 1 (f x+1)
      rw [Nat.cast_one] at e
      exact e.symm
  exact rotation (p.add (.lit 1)) h

theorem Colors.monomial {N : X → ℕ} (p : Can Γ a) (q : Can Γ b) :
    Colors Γ fun x => monomialCost (N x) (a x) (b x) :=
  ite p.zero zero ((unitTurn (p.add (q.sub (.lit 1)))).scale q)

theorem Series.monomial (p : Series Γ u) (d : Brief Γ n)
    (b : Index Γ i) (h : ∀ x, 0<n x) :
    Colors Γ fun x => digit (h x) (tau (n x)^(i x).val) (u x) := by
  have t := (timeVar d).pow (b.brief d) d
  have r : Colors Γ fun x => ∑ j : Fin (n x),
      weightAt (h x) (u x) (tau (n x)^(i x).val) j •
        monomialCost (n x) j.val (i x).val := by
    apply Colors.sumFin d
    intro Y Δ v j k
    exact (Colors.monomial k.can (b.can.pull v)).scale
      ((p.pull v).weight (t.pull v) (d.pull v) k fun y => h (v y))
  exact (Colors.ite b.can.zero .zero r.neg).congr fun x => (split_digit _ _ _).symm

theorem Series.digit (p : Series Γ u) (q : Series Γ w) (d : Brief Γ n)
    (r : ∀ x, Permitted (h x) (u x) (w x)) :
    Colors Γ fun x => digit (h x) (u x) (w x) := by
  refine (Colors.sumFin (F:=fun x i =>
    weightAt (h x) (u x) (w x) i • Residues.digit (h x) (tau (n x)^i.val) (w x))
    d ?_).congr fun x => (expand_digit (r x)).symm
  intro Y Δ v j b
  have z := d.pull v
  exact ((q.pull v).monomial z b (fun y => h (v y))).scale
    ((p.pull v).weight (q.pull v) z b fun y => h (v y))

end WilliamsSSE.Paper.Fast
end
