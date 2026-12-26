import Paper.TimeRim

/-! # The initial Schur matrix and a rank-one update in polynomial time -/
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

theorem Boards.make (c : Brief Γ l)
    (a : Tiles Γ (fun x => (F x).a))
    (b : ∀ {Y : Type} {Δ : View Y} (v : Query Δ Γ) {j : ∀ y, Fin (l (v y))},
      Index Δ j → Series Δ (fun y => (F (v y)).b (j y)))
    (t : ∀ {Y : Type} {Δ : View Y} (v : Query Δ Γ) {j : ∀ y, Fin (l (v y))},
      Index Δ j → Series Δ (fun y => (F (v y)).c (j y)))
    (e : Series Γ (fun x => (F x).e)) : Boards Γ F := by
  intro Y Δ v i j u w
  apply Series.rim (c.pull v) u
  · intro Z Θ f k r
    apply Series.rim (c.pull (v.comp f)) (w.pull f)
    · intro U Λ g p s
      exact a ((v.comp f).comp g) (r.pull g) s
    exact b (v.comp f) r
  · apply Series.rim (c.pull v) w
    · intro Z Θ f k r
      exact t (v.comp f) r
    exact e.pull v

theorem Boards.start {k : ∀ x, Fin (m x)} (p : Entries Γ R) (q : Entries Γ S)
    (a : Brief Γ m) (c : Brief Γ l) (d : Brief Γ n) (r : Index Γ k) :
    Boards Γ fun x => start (n x) (R x) (S x) (k x) := by
  apply Boards.make c
  · intro Y Δ v i j b e
    have t := d.pull v
    apply Series.sub (Series.choose (b.eq e) (.one t) .zero) _ t
    apply Series.mul (.timeVar t) _ t
    apply Series.sumFin t (a.pull v)
    intro Z Θ f u s
    let h := v.comp f
    have z := t.pull f
    exact Series.choose (s.lt (r.pull h))
      ((Series.int (q h (b.pull f) s) z).mul (Series.int (p h s (e.pull f)) z) z) .zero
  · intro Y Δ v i b
    have t := d.pull v
    exact ((Series.timeVar t).mul (Series.int (q v b (r.pull v)) t) t).neg t
  · intro Y Δ v i b
    exact (Series.int (p v (r.pull v) b) (d.pull v)).neg (d.pull v)
  exact .one d

theorem Boards.step (p : Boards Γ F) (b : Index Γ j) (d : Brief Γ n) :
    Boards Γ fun x => Paper.Scan.step (F x) (j x) := by
  have h : Index Γ (fun x => (j x).castSucc) := b.can
  intro Y Δ v i k r s
  have z := d.pull v
  have t := p.raw
  exact ((t v r s).sub ((((t v r (h.pull v)).mul
    ((t v (h.pull v) (h.pull v)).recip z) z)).mul (t v (h.pull v) s) z) z).congr
    fun _ => (square_step ..).symm

end WilliamsSSE.Paper.Fast
end
