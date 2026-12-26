import Paper.BoundedDecoder

/-!
# The optional decoder succeeds precisely on the image of the encoder
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine.Bit.BoundedRun
open Primrec
open ShortLag (digits)

open Tapes
open scoped Classical

def unpack (w : List Bool) : Option (Code × Code) :=
  if Canonical w then some (readPair w) else none

theorem unpack_primitive : Primrec unpack :=
  Primrec.ite canonical_primitive (option_some.comp read_primitive) (Primrec.const none)

theorem unpack_code (u : Binary.Instances) :
    unpack (stream (Binary.code u)) = some (records u) := by
  rw [unpack,if_pos (canonical_code u),read_code]

theorem unpack_iff (w : List Bool) (p : Code × Code) :
    unpack w = some p ↔
    ∃ u : Binary.Instances, stream (Binary.code u) = w ∧ records u = p := by
  constructor
  · intro h
    unfold unpack at h
    split at h
    next e =>
      obtain rfl := Option.some.inj h
      refine ⟨(decode (readPair w).1,decode (readPair w).2),e.rebuild,?_⟩
      exact (read_code _).symm.trans (congrArg readPair e.rebuild)
    contradiction
  rintro ⟨u,rfl,rfl⟩
  exact unpack_code u

theorem unique (w : List Bool) (h : Canonical w) :
    ∃! u : Binary.Instances, stream (Binary.code u) = w := by
  refine ⟨(decode (readPair w).1,decode (readPair w).2),h.rebuild,?_⟩
  rintro ⟨A,B⟩ rfl
  rw [read_code]
  simp only [records,decode_record]

end WilliamsSSE.Paper.Machine.Bit.BoundedRun
end
