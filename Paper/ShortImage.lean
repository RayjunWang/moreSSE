import Paper.ShortGroup
import Paper.ObstructionGroup

/-!
# The subgroup of the relative kernel using actual periodic permutations
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy
open WilliamsSSE.Periods
open WilliamsSSE.Signed (Mat)
open scoped Classical Fin.CommRing Fin.NatCast
open WilliamsSSE.Orbits
variable {m n r N : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat r r}

open Obstruction
namespace ShortMap

def character (h : 0 < N) (p : ShortMap N A B) : Kernel h :=
  Obstruction.read h ((SG.plan N).value p.tables)

theorem character_comp (h : 0 < N) (p : ShortMap N A B) (q : ShortMap N B C) :
    character h (p.thenMap q) = character h p + character h q := by
  unfold character
  rw [tables_comp,← map_add]
  exact congrArg (Obstruction.read h) (Plan.value_comp (SG.plan N) p.tables q.tables)

theorem character_inverse (h : 0 < N) (p : ShortMap N A B) :
    character h p.back = - character h p := by
  unfold character
  rw [tables_back,← map_neg]
  exact congrArg (Obstruction.read h) (Plan.value_inverse (SG.plan N) p.tables)

theorem image (h : 0 < N) (A : Mat m m) (z : Kernel h) :
    z ∈ periodic h A ↔ ∃ p : ShortMap N A A, character h p = z := by
  rw [names]
  constructor
  · rintro ⟨p,e⟩
    exact ⟨join p,by rw [character,tables_join,e]⟩
  rintro ⟨p,e⟩
  exact ⟨p.tables,e⟩

end ShortMap

end WilliamsSSE.Paper.Conjugacy
end
