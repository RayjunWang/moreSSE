import Paper.ShortDescend

/-!
# A prescribed lift at every finite depth
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ShortEdges
open Williams Williams.Components WilliamsSSE.Bridge WilliamsSSE.Signed WilliamsSSE.Paper
open Matrix Polynomial Periods Decoration
open scoped Fin.CommRing Fin.NatCast
variable {m n l d : ℕ} {A : Mat m m} {B : Mat n n} {g : Fin m → Fin n}
variable {t : ℕ} {C : Mat l l} {r : Fin l → ℕ}
variable {M : Type} [AddCommGroup M] [Module Z M]
  (a : Cover A C r t) (c : Fin l → M)

namespace Cover

theorem bounded (o : Ordered C r) (h : ℕ) (s : ∀ i, r i ≤ t+h) : a.Lift c := by
  induction h generalizing t m A with
  | zero => exact a.terminal c s
  | succ h ih =>
    let v := Layer.number a (Fintype.equivFin (Layer.Index a.loc r t)).symm
    apply a.descend c v o
    apply ih
    intro i
    have := s i
    omega

theorem lift (o : Ordered C r) : a.Lift c := by
  apply a.bounded c o (Finset.univ.sup r)
  intro i
  exact le_trans (Finset.le_sup (f := r) (Finset.mem_univ i)) (Nat.le_add_left _ _)

end Cover

end WilliamsSSE.Paper.ShortEdges
end
