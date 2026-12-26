import Paper.TimeResolved

/-! # Polynomial-time access to the principal pivot exponents modulo a factorial -/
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

theorem Boards.initial (p : Entries Γ fun x => ints (E x))
    (a : Brief Γ m) (d : Brief Γ n) :
    Boards Γ fun x => initialBoard (n x) (E x) := by
  apply Boards.make a
  · intro Y Δ v i j r s
    have z := d.pull v
    refine ((Series.choose (r.eq s) (.one z) .zero).sub
      ((Series.timeVar z).mul (Series.int (p v r s) z) z) z).congr fun y => ?_
    simp [initialBoard,Bridge.turn,Matrix.one_apply,Bridge.cm,apply_ite,tau]
  · intros;exact .zero
  · intros;exact .zero
  exact .zero

theorem Entries.pivotSeries (p : Entries Γ fun x => ints (E x))
    (a : Brief Γ m) (d : Brief Γ n) (r : Index Γ u₁) :
    Series Γ fun x => (pivotData (n x) (E x) (u₁ x)).val := by
  have z := d.add (.lit 1)
  have t := (Boards.initial p a z).through r a z
  have e : Index Γ fun x => (u₁ x).castSucc := r.can
  refine ((Series.one z).sub (t.raw.get e e) z).congr fun x => ?_
  simp only [squareBoard,rim_cast,pivotData,resolved_diag (Nat.succ_pos (n x))]

theorem Entries.approx (p : Entries Γ fun x => ints (E x))
    (a : Brief Γ m) (d : Brief Γ n) (r : Index Γ u₁) (s : Index Γ i) :
    Can Γ fun x => approximation (pivotData (n x) (E x) (u₁ x)) (i x) := by
  have t := d.add (.lit 1)
  have b : Index Γ (fun x => (i x).succ) := s.can.add (.lit 1)
  exact (p.pivotSeries a d r).weight (.one t) t b (fun x => Nat.succ_pos _)

end WilliamsSSE.Paper.Fast
end
