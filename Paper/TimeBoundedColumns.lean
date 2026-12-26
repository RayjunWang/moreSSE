import Paper.TimeIntegralBase

/-! # Time bounds for the elementary column updates -/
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

theorem Entries.choose {A B : ∀ x, Pivot.Z (m x) (n x)}
    {S : X → Prop} (s : Test Γ S) [DecidablePred S] (a : Entries Γ A) (b : Entries Γ B) :
    Entries Γ fun x => if S x then A x else B x := by
  intro Y Δ v i j r t
  refine (Signed.choose (s.pull v) (a v r t) (b v r t)).congr fun y => ?_
  dsimp only
  split <;> rfl

theorem Entries.branch {A : ∀ x, Pivot.Z (m x) (n x)}
    {S : X → Prop} (s : Test Γ S) (a : Entries (Γ.sub S) fun x => A x)
    (b : Entries (Γ.sub fun x => ¬S x) fun x => A x) :
    Entries Γ A := by
  intro Y Δ v i j r t
  apply Signed.branch (s.pull v)
  · exact a (v.restrict S) (r.pull (Query.incl _ _)) (t.pull (Query.incl _ _))
  exact b (v.restrict fun x => ¬S x) (r.pull (Query.incl _ _)) (t.pull (Query.incl _ _))

theorem Entries.initial (a : Entries Γ B) (u : Brief Γ r) (d : Can Γ D) :
    Entries Γ fun x => ColumnBasis.initial (D x) (B x) := by
  intro Y Δ w i j g h
  have z := u.can.pull w
  have e := Signed.natural (d.pull w)
  apply Signed.branch (h.can.lt z)
  · let t := Query.incl Δ (fun y => (j y).val < r (w y))
    exact ((Signed.choose (g.can.eq h.can) e (.lit 0)).pull t).congr
      fun y => by simp only [ColumnBasis.initial,of_apply,dif_pos y.property,t,Query.incl]
  let t := Query.incl Δ (fun y => ¬ (j y).val < r (w y))
  have s : Index (Δ.sub (fun y => ¬ (j y).val < r (w y))) (n:=fun y => m (w (t y)))
      fun y => ⟨(j (t y)).val - r (w (t y)),by
        have a : (j (t y)).val < r (w (t y)) + m (w (t y)) := (j (t y)).isLt
        have b : ¬ (j (t y)).val < r (w (t y)) := y.property
        omega⟩ :=
    (h.can.sub z).pull t
  exact ((a (w.comp t) (g.pull t) s).mod (e.pull t)).congr fun y => by
    simp only [ColumnBasis.initial,of_apply,dif_neg y.property,t,Query.incl,Query.comp]

theorem Entries.exchange (a : Entries Γ C) (d : Can Γ D)
    (u : Index Γ p) (b : Index Γ v) :
    Entries Γ fun x => ColumnBasis.exchange (D x) (C x) (p x) (v x) := by
  have f : Index Γ fun x => slot (m x) (p x) := u.can
  have t := (a.get u f).div (a.get u b)
  intro Y Δ w i j g h
  have q := a w g (b.pull w)
  have s := (a w g (f.pull w)).sub ((t.pull w).mul q)
  have e := ((u.can.pull w).add (.lit 1)).le g.can
  have r := Signed.choose e (s.mod (.natural (d.pull w))) s
  exact Signed.choose (h.eq (f.pull w)) q (Signed.choose (h.eq (b.pull w)) r (a w g h))

theorem Entries.tick (a : Entries Γ C) (d : Can Γ D) (u : Index Γ p) (b : Index Γ v) :
    Entries Γ fun x => ColumnBasis.tick (D x) (C x) (p x) (v x) :=
  Entries.choose ((a.get u b).eq (.lit 0)) a (a.exchange d u b)

end WilliamsSSE.Paper.Fast
end
