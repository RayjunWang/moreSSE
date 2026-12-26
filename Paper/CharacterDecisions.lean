import Paper.CharacterChecks

/-!
# Correctness of the two computable realization tests
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.CharacterAlgorithm
open Primrec Williams.StationaryTriangles Williams.PositiveDelay
open WilliamsSSE.Signed WilliamsSSE.Characters
variable {α : Type} [Primcodable α]

open Williams Williams.Components Stationary Decoration Orbits Periods
variable {m n N : ℕ} {A : Mat m m} {B : Mat n n} {g : D A ≃ₗ[ℤ] D B}
  {u t : Digits} {d a : ℕ} {f : Request → List ℕ}

theorem Returns.zero (h : Returns f) (p : Valid (pack A B u t d a))
    (r : Describes g.symm.toLinearMap (read m n u) a)
    (e : PrimitiveGraph A) (e' : PrimitiveGraph B) (l : SG.Tail A N) (s : Ordered g) :
    zeroTest f (pack A B u t d a,N) = 1 ↔ WordAction g.symm := by
  have w := h.word s.1 p r N
  rw [(Forward.realization e e' l s w).1]
  have k : Membership.matrix ((pack A B u t d a).1,N,f (pack A B u t d a,N)) = A :=
    Checks.rectangle_flatten A
  unfold zeroTest acceptsBit
  simp only [accepts,Membership.InGroup,Membership.cutoff]
  rw [k]
  simp [Machine.bit,p]
  exact Iff.rfl

theorem Returns.marked (h : Returns f) (p : Valid (pack A B u t d a))
    (r : Describes g.symm.toLinearMap (read m n u) a)
    (e : PrimitiveGraph A) (e' : PrimitiveGraph B) (l : SG.Tail A N) (s : Ordered g)
    (q : Plan.Match N A B) :
    matchTest f ((pack A B u t d a,N),List.ofFn (fun i => ((SG.plan N).value q i).val)) = 1 ↔
      Induces g.symm q := by
  obtain ⟨v,w,_⟩ := Forward.signed s.1 N
  rw [(Forward.realization e e' l s w).2 q]
  have b : List.ofFn (fun i => (v i).val) = List.ofFn (fun i => ((SG.plan N).value q i).val)
      ↔ v = (SG.plan N).value q := by
    constructor
    · intro h'
      simpa only [unpack_values] using congrArg (unpack N) h'
    · intro h'
      rw [h']
  simp [matchTest,matchesBit,Machine.bit,p,h.2 p r w,b]

end WilliamsSSE.Paper.CharacterAlgorithm
end
