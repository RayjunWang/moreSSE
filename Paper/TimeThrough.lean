import Paper.TimeBoard

/-! # Iterated Schur updates and the two legal symbols at a crossing -/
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

theorem Boards.through (p : Boards Γ F) (b : Index Γ j) (c : Brief Γ l)
    (d : Brief Γ n) : Boards Γ fun x => through (F x) (j x).val := by
  refine Tiles.iterate (w:=fun x k => squareBoard (Paper.Scan.through (F x) k))
    (b.brief c) (c.add (.lit 1)) d p.raw ?_
  intro Y Δ v k q e t
  have s : ∀ y, k y < l (v y) := fun y => lt_trans (e y) (j (v y)).isLt
  have r : Index Δ (n:=fun y => l (v y)) fun y => ⟨k y,s y⟩ := q.can
  have u : Boards Δ fun y => Paper.Scan.through (F (v y)) (k y) := t
  exact (u.step r (d.pull v)).raw.congr fun y => by rw [through_succ _ (s y)]

theorem Series.cross {r : ∀ x, RingAt (n x)}
    (A : Series Γ u) (B : Series Γ w) (C : Series Γ t) (E : Series Γ r)
    (d : Brief Γ n) (a : ∀ x, aug (h x) (u x)=1)
    (b : ∀ x, aug (h x) (w x)=0) (e : ∀ x, aug (h x) (r x)=1) :
    Colors Γ fun x => crossing (h x) (u x) (w x) (t x) (r x) := by
  have s x := legal (c:=t x) (a x) (b x) (e x)
  have D := (A.mul E d).sub (B.mul C d) d
  have J := A.recip d
  exact ((B.neg d).digit (C.mul (D.recip d) d) d fun x => (s x).2.1).add
    (A.digit (((Series.one d).sub (D.mul J d) d).mul J d) d fun x => (s x).2.2)

theorem Boards.reward (p : Boards Γ F) (b : Index Γ j) (c : Brief Γ l)
    (d : Brief Γ n) (q : ∀ x, Good (h x) (F x) (j x).val) :
    Colors Γ fun x => reward (h x) (F x) (j x) := by
  have v : Index Γ (fun x => (j x).castSucc) := b.can
  have z : Index Γ (fun x => Fin.last (l x)) := c.can
  have A : Series Γ (fun x => (F x).a (j x) (j x)) :=
    (p.raw.get v v).congr fun x => by simp only [squareBoard,rim_cast]
  have B : Series Γ (fun x => (F x).b (j x)) :=
    (p.raw.get v z).congr fun x => by simp only [squareBoard,rim_cast,rim_last]
  have C : Series Γ (fun x => (F x).c (j x)) :=
    (p.raw.get z v).congr fun x => by simp only [squareBoard,rim_cast,rim_last]
  have E : Series Γ (fun x => (F x).e) :=
    (p.raw.get z z).congr fun x => by simp only [squareBoard,rim_last]
  exact A.cross (h:=h) B C E d (fun x => ((q x).diag _ _ le_rfl le_rfl).trans (if_pos rfl))
    (fun x => (q x).col _) (fun x => (q x).endpt)

end WilliamsSSE.Paper.Fast
end
