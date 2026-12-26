import Paper.BlockPeriodic
import Paper.PathTransport

/-!
# Transport through the actual block code and the initial incidence map
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy.HigherBlock
open WilliamsSSE.Periods Decoration
open WilliamsSSE.Signed (Mat)
open scoped Classical Fin.CommRing Fin.NatCast
variable {m n k l N : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat k k}

open Stationary

structure Recoding (A : Mat m m) (B : Mat n n) (l : ℕ) extends Expansion A B l where
  map : D A ≃ₗ[ℤ] D B
  order : Ordered map
  model : Models map.symm.toLinearMap labels.origin 0

theorem recode (A : Mat m m) (t : 0 < l) :
    ∃ n, ∃ B : Mat n n, Nonempty (Recoding A B l) := by
  obtain ⟨n,B,⟨w⟩⟩ := expand A t
  obtain ⟨g,o,r⟩ := ordered w.raw
  exact ⟨n,B,⟨⟨w,g,o,r⟩⟩⟩

namespace Recoding
variable {r l' : ℕ} {F : Mat r r}

def transfer (x : Recoding A C l) (y : Recoding B F l') (p : ShortMap N A B) :
    ShortMap N C F :=
  ((x.periodic N).back.thenMap p).thenMap (y.periodic N)

theorem transport (x : Recoding A C l) (y : Recoding B F l')
    {g : D A ≃ₗ[ℤ] D B} (s : StationaryIso g) :
    StationaryIso ((x.map.symm.trans g).trans y.map) :=
  StationaryIso.join y.order.1 (s.join x.order.inv.1)

theorem delta (x : Recoding A C l) (y : Recoding B F l')
    (h : 0 < N) {g : D A ≃ₗ[ℤ] D B} (s : StationaryIso g) (p : ShortMap N A B) :
    Forward.delta h (x.transport y s) (x.transfer y p).tables =
      Forward.delta h s p.tables :=
  delta_transport h x.order.inv.1 s y.order.1 (x.backward x.model N) p (y.forward y.model N)

theorem omega (x : Recoding A C l) (y : Recoding B F l')
    (h : 0 < N) {g : D A ≃ₗ[ℤ] D B} (s : StationaryIso g) :
    identify h y.order.inv.1 (Forward.omegaClass h (x.transport y s)) =
      Forward.omegaClass h s := by
  have e := omega_transport h x.order.inv.1 s y.order.1 (x.backward x.model N)
    (y.forward y.model N)
  exact (congrArg (identify h y.order.inv.1) e).trans (identify_inverse h y.order.1 _)

end Recoding

end WilliamsSSE.Paper.Conjugacy.HigherBlock
end
