import Paper.TimeAnnihilator

/-! # Evaluation of the torus crossing at two positive degrees -/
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

open Sorting (zeta zeta_aug zeta_val torus symbol)

theorem Series.zeta (d : Brief Γ n) (b : Index Γ i) (h : ∀ x, 0<n x) :
    Series Γ (fun x => (zeta (h x) ((i x).val+1) : RingAt (n x))) :=
  ((one d).sub ((timeVar d).pow ((b.brief d).add (.lit 1)) d) d).congr
    fun _ => (zeta_val _ (Nat.succ_pos _)).symm

theorem Series.unitInv {F : ∀ x, (RingAt (n x))ˣ}
    (p : Series Γ (fun x => (F x : RingAt (n x)))) (d : Brief Γ n)
    (q : ∀ x, aug (h x) (F x : RingAt (n x))=1) :
    Series Γ (fun x => (↑(F x)⁻¹ : RingAt (n x))) := by
  refine (p.recip d).congr fun x => ?_
  exact left_inv_eq_right_inv
    (by rw [mul_comm];exact Paper.Scan.reciprocal (q x)) (Units.mul_inv (F x))

theorem Colors.torusPair {j : ∀ x, Fin (n x)} (d : Brief Γ n)
    (a : Index Γ i) (b : Index Γ j) (h : ∀ x, 0 < n x) :
    Colors Γ fun x => (torus (h x)).pair ((i x).val+1) ((j x).val+1) := by
  have u := Series.zeta d a h
  have w := Series.zeta d b h
  have z := u.unitInv d (fun x => zeta_aug (h x) _)
  have r := ((Series.one d).sub w d).mul z d
  apply Colors.neg
  apply Series.digit (h:=h) u r d
  intro x
  simp [Permitted,zeta_aug]

end WilliamsSSE.Paper.Fast
end
