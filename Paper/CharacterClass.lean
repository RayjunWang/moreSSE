import Paper.CharacterOutput

/-!
# Effective representatives for the comparison and its quotient
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.CharacterAlgorithm
open Primrec Williams.StationaryTriangles Williams.PositiveDelay
open WilliamsSSE.Signed WilliamsSSE.Characters
variable {α : Type} [Primcodable α]

open Stationary Periods Orbits
variable {m n N : ℕ} {A : Mat m m} {B : Mat n n}
    {g : D A ≃ₗ[ℤ] D B} {u t : Digits} {d a : ℕ}

theorem Returns.class_formula {f : Request → List ℕ} (h : Returns f)
    (s : StationaryIso g) (p : Valid (pack A B u t d a))
    (r : Describes g.symm.toLinearMap (read m n u) a) (e : 0 < N) :
    Forward.omegaClass e s = QuotientAddGroup.mk
      (-(Forward.symbols e (unpack N (f (pack A B u t d a,N))))) :=
  Forward.modulo e s (h.word s p r N)

theorem Returns.comparison {f : Request → List ℕ} (h : Returns f)
    (s : StationaryIso g) (p : Valid (pack A B u t d a))
    (r : Describes g.symm.toLinearMap (read m n u) a) (e : 0 < N)
    (q : Plan.Match N A B) :
    Forward.delta e s q = Forward.symbols e ((SG.plan N).value q) -
      Forward.symbols e (unpack N (f (pack A B u t d a,N))) :=
  Forward.comparison e s (h.word s p r N) q

end WilliamsSSE.Paper.CharacterAlgorithm
end
