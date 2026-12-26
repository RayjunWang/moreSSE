import Paper.GyrationCoordinates
import Paper.ShortImage

/-!
# From the printed coordinate sum to the character of an actual periodic map
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.SignGyration
open Finset WilliamsSSE.Orbits WilliamsSSE.Periods
open WilliamsSSE.Signed (Mat)
variable {N d m n : ℕ}

open Conjugacy
variable {r : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat r r}

def coordinates (p : ShortMap N A B) : SG.Vector N :=
  fun j => (p.tables j).index + bitSum (signAt p.tables) j • Orbits.half (j.val+1)

theorem tables_read (p : ShortMap N A B) :
    coordinates p = (SG.plan N).value p.tables :=
  funext (fun j => (formula p.tables j).symm)

theorem composition (p : ShortMap N A B) (q : ShortMap N B C) :
    coordinates (p.thenMap q) = coordinates p + coordinates q := by
  rw [tables_read,tables_read,tables_read,ShortMap.tables_comp]
  exact Plan.value_comp _ _ _

theorem negation (p : ShortMap N A B) :
    coordinates p.back = - coordinates p := by
  rw [tables_read,tables_read,ShortMap.tables_back]
  exact Plan.value_inverse _ _

theorem actual (h : 0 < N) (p : ShortMap N A B) :
    Obstruction.read h (coordinates p) = p.character h := by
  rw [tables_read]
  rfl

theorem image (h : 0 < N) (A : Mat m m) (z : Obstruction.Kernel h) :
    z ∈ Obstruction.periodic h A ↔
      ∃ p : ShortMap N A A, Obstruction.read h (coordinates p) = z := by
  simp_rw [actual]
  exact ShortMap.image h A z

end WilliamsSSE.Paper.SignGyration
end
