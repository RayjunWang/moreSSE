import Paper.TimeFrameRead

/-! # Summing the charges of the two ladders in polynomial time -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Finset Williams.PositiveDelay
namespace Stair
variable {m k l r i N : X → ℕ} {F : ∀ x, Pivot.Z (m x) (m x)}
  {G : ∀ x, Pivot.Z (n x) (n x)} {U : ∀ x, Pivot.Z (m x) (n x)}
  {h : ∀ x, 0<N x} {C D : ∀ x, Frame (m x)}

theorem bill_time (p : Entries Γ F) (a : Brief Γ m) (s : Readable Γ C)
    (t : Readable Γ D) (d : Brief Γ N) (h : ∀ x, 0<N x) (op : Bool) :
    Colors Γ fun x => bill (h x) (F x) (C x) (D x) op := by
  have r := s.mat.solve t.mat a s.rank
  have u := t.mat.solve (p.mul s.mat a) a t.rank
  cases op
  · exact r.total u s.rank t.rank d h
  exact r.transpose.total u.transpose t.rank s.rank d h

theorem charges_time (p : Entries Γ F) (q : Entries Γ U) (a : Brief Γ m)
    (b : Brief Γ n) (r : Brief Γ l) (s : Readable Γ C)
    (d : Brief Γ N) (h : ∀ x, 0<N x) (op : Bool) :
    Colors Γ fun x => charges (h x) (F x) (U x) (l x) (C x) op (l x) := by
  unfold charges
  apply Colors.sumRange r
  intro Y Δ w j t u
  have z : Brief Δ j := ⟨t,(r.short.pull w).mono fun y => (u y).le⟩
  have e {j : Y → ℕ} (z : Brief Δ j) := Readable.between (p.pull w) (q.pull w) (a.pull w) (b.pull w)
    (r.pull w) (s.pull w) z
  exact bill_time (p.pull w) (a.pull w) (e z) (e (z.add (.lit 1))) (d.pull w) (fun y => h (w y)) op

theorem total_time (p : Entries Γ F) (o : Entries Γ G) (q : Entries Γ U)
    (a : Brief Γ m) (b : Brief Γ n) (r : Brief Γ l) (d : Brief Γ N) (h : ∀ x, 0<N x) :
    Colors Γ fun x => totalCharges (h x) (F x) (G x) (U x) (l x) := by
  have s := Readable.middle p q a b r
  have t := s.dual q a
  exact (charges_time p q a b r s d h false).add
    (charges_time o.transpose t.mat b t.rank r t d h true)

end Stair

end WilliamsSSE.Paper.Fast
end
