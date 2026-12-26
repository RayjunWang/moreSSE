import Paper.BlockAction

/-!
# Lemma 4.4 for arbitrary independent changes of both word lengths
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy.HigherBlock
open WilliamsSSE.Periods Decoration
open WilliamsSSE.Signed (Mat)
open scoped Classical Fin.CommRing Fin.NatCast
variable {m n k l N : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat k k}

open Stationary
namespace Recoding
variable {a b r i j t : ℕ} {E : Mat a a} {F : Mat b b} {H : Mat r r}

/-- Quotients at two target presentations are compared by returning
both to the original target. The arrow on periodic points uses each
block's first letter at time zero. -/
theorem independent (x : Recoding A C l) (y : Recoding B E i)
    (x' : Recoding A F j) (y' : Recoding B H t)
    (h : 0 < N) {g : D A ≃ₗ[ℤ] D B} (s : StationaryIso g) (p : ShortMap N A B) :
    Forward.delta h (x.transport y s) (x.transfer y p).tables =
      Forward.delta h (x'.transport y' s) (x'.transfer y' p).tables ∧
    identify h y.order.inv.1 (Forward.omegaClass h (x.transport y s)) =
      identify h y'.order.inv.1 (Forward.omegaClass h (x'.transport y' s)) :=
  ⟨(x.delta y h s p).trans (x'.delta y' h s p).symm,
    (x.omega y h s).trans (x'.omega y' h s).symm⟩

theorem available (A : Mat m m) {N : ℕ} (h : 3*N+1 ≤ l) :
    ∃ n, ∃ B : Mat n n, Nonempty (Recoding A B l) :=
  recode A (by omega)

end Recoding

end WilliamsSSE.Paper.Conjugacy.HigherBlock
end
