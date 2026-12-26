import Paper.LocalityRim
import Paper.LocalityCompanion

/-! # The comparison is unchanged on lengthening the two delay lines -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Locality
open Williams Williams.StationaryTriangles WilliamsSSE.Calm WilliamsSSE.Bridge
open Matrix Polynomial WilliamsSSE.Delay WilliamsSSE.Elementary Filter
variable {I : Type} [Fintype I] [DecidableEq I] {M : Type} [AddCommGroup M] [Module Z M]
  {N m k d w H : ℕ} {A B D C E T : Block I} {a b : I → M}
  {s : I → ℤ} {P Q : Matrix I I Z}

theorem higher (u : Fits H P) (v : Fits H Q) (r : Model P a) (s : Model Q b)
    (h : Agree N P Q) (o : Fin m ≃ Site H I) (p : Fin d ≃ Site (H+1) I) :
    Stack.toll N o P Q a b = Stack.toll N p P Q a b := by
  let f := (Fintype.equivFin (Half H I)).symm
  let g := big H I
  have l : Walk height (companion (H+1) P) := (bounded _ (lane_pos P)).walk
  have k : Walk height (companion (H+1) Q) := (bounded _ (lane_pos Q)).walk
  have w := companion_near (H:=H+1) h
  have e := delete_rows (bottom_rows u) (bottom_rows v) l k w
    (Delay.model (u.mono (Nat.le_succ H)) r) (Delay.model (v.mono (Nat.le_succ H)) s) f p
  have y := delete_cols (t:=height ∘ g)
    (x:=labels (H+1) a ∘ g) (y:=labels (H+1) b ∘ g) (top_cols H P) (top_cols H Q)
    (fun i j => l (g i) (g j)) (fun i j => k (g i) (g j))
    (fun i j => w (g i) (g j)) (Delay.model u r) (Delay.model v s)
    (top_zero a) (top_zero b) o f
  exact y.trans e.symm

theorem extend_height (u : Fits H P) (v : Fits H Q) (r : Model P a) (s : Model Q b)
    (h : Agree N P Q) (o : Fin m ≃ Site H I) {L : ℕ} (z : H < L)
    (p : Fin d ≃ Site L I) : Stack.toll N o P Q a b = Stack.toll N p P Q a b := by
  induction L, z using Nat.le_induction generalizing d with
  | base => exact higher u v r s h o p
  | succ L l ih =>
    let f := (Fintype.equivFin (Site L I)).symm
    exact (ih f).trans (higher (u.mono (by omega)) (v.mono (by omega)) r s h f p)

end WilliamsSSE.Paper.Locality
end
