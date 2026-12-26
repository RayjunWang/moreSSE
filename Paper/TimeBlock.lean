import Paper.TimeDigit

/-! # Flattening a table of truncated polynomials to a bounded integer matrix -/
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
variable {A B : ∀ x, Fin (l x) → Fin (l x) → RingAt (n x)}

def Tiles (Γ : View X) {l n : X → ℕ} (A : ∀ x, Fin (l x) → Fin (l x) → RingAt (n x)) :=
  ∀ ⦃Y : Type⦄ ⦃Δ : View Y⦄ (v : Query Δ Γ) {i j : ∀ y, Fin (l (v y))},
    Index Δ i → Index Δ j → Series Δ fun y => A (v y) (i y) (j y)

def tilesCode {L N : ℕ} (A : Fin L → Fin L → RingAt N) :
    Matrix (Fin (L*N)) (Fin (L*N)) ℤ :=
  Matrix.of fun r s =>
    let i := finProdFinEquiv.symm r
    let j := finProdFinEquiv.symm s
    stock (A i.1 j.1) i.2 j.2

theorem tiles_small {L N : ℕ} (A : Fin L → Fin L → RingAt N) :
    Pivot.Small (cap N).size (tilesCode A) := by
  intro i j
  exact clip_small (cap_pos N) (jet N (A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1))
    (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2

theorem Tiles.record (p : Tiles Γ A) (c : Brief Γ l) (d : Brief Γ n) :
    Entries Γ fun x => tilesCode (A x) := by
  intro Y Δ v i j r s
  have h := (grid (c.pull v) (d.pull v)).atIndex r
  have e := (grid (c.pull v) (d.pull v)).atIndex s
  exact (p v h.fst e.fst).raw.get h.snd e.snd

theorem Tiles.decode (c : Brief Γ l) (d : Brief Γ n)
    (p : Entries Γ fun x => tilesCode (A x)) : Tiles Γ A := by
  intro Y Δ v i j r s Z Θ w a b f g
  let t := v.comp w
  have h := grid_known (k:=a) (l:=fun z => i (w z)) (c.pull t) (d.pull t) (r.pull w) f
  have e := grid_known (k:=b) (l:=fun z => j (w z)) (c.pull t) (d.pull t) (s.pull w) g
  refine (p t h.index e.index).congr fun z => ?_
  change stock (A (v (w z)) (finProdFinEquiv.symm (finProdFinEquiv (i (w z),a z))).1
    (finProdFinEquiv.symm (finProdFinEquiv (j (w z),b z))).1)
    (finProdFinEquiv.symm (finProdFinEquiv (i (w z),a z))).2
    (finProdFinEquiv.symm (finProdFinEquiv (j (w z),b z))).2 = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]

theorem Tiles.pull (p : Tiles Γ A) (v : Query Δ Γ) :
    Tiles Δ (fun y => A (v y)) := by
  intro Z Θ w i j r s
  exact p (v.comp w) r s

theorem Tiles.get (p : Tiles Γ A) {i j : ∀ x, Fin (l x)} (r : Index Γ i) (s : Index Γ j) :
    Series Γ fun x => A x (i x) (j x) := p (Query.id _) r s

theorem Tiles.congr (p : Tiles Γ A) (e : ∀ x, A x=B x) : Tiles Γ B := funext e ▸ p

theorem Tiles.iterate {w : ∀ x, ℕ → Fin (l x) → Fin (l x) → RingAt (n x)}
    (p : Brief Γ a) (c : Brief Γ l) (d : Brief Γ n) (z : Tiles Γ fun x => w x 0)
    (s : ∀ {Y : Type} {Δ : View Y} (v : Query Δ Γ) {l : Y → ℕ},
      Brief Δ l → (∀ y, l y < a (v y)) → Tiles Δ (fun y => w (v y) (l y)) →
      Tiles Δ (fun y => w (v y) (l y+1))) :
    Tiles Γ (fun x => w x (a x)) := by
  apply Tiles.decode c d
  refine Entries.iterate (w:=fun x j => tilesCode (w x j)) p (c.mul d) (c.mul d)
    (z.record c d) d.cap.length (fun _ _ _ => tiles_small _) ?_
  intro Y Δ v l b e u
  have f := c.pull v
  have g := d.pull v
  exact (s v b e (Tiles.decode f g u)).record f g

end WilliamsSSE.Paper.Fast
end
