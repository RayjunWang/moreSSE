import Paper.ShortRealize
import Paper.ForwardPrescribed

/-!
# The mixing criterion with an arbitrary prescribed bijection of short points
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy
open WilliamsSSE.Periods
open WilliamsSSE.Signed (Mat)
open scoped Classical Fin.CommRing Fin.NatCast
open WilliamsSSE.Orbits
variable {m n r N : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat r r}
open Stationary Williams.Components

theorem prescribed_mixing {g : D A ≃ₗ[ℤ] D B} (h : 0 < N)
    (a : PrimitiveGraph A) (b : PrimitiveGraph B)
    (t : SG.Tail A N) (o : Ordered g) (p : ShortMap N A B) :
    Prescribed g.symm p ↔ Forward.delta h (g:=g) o.1 p.tables = 0 :=
  (prescribed_iff g.symm p).trans ((Forward.primitive h a b t o).2 p.tables)

end WilliamsSSE.Paper.Conjugacy
end
