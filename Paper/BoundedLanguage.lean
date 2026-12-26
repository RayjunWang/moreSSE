import Paper.BoundedParse
import Paper.FormatDynamical
import Paper.BoundedDecider

/-!
# One primitive recursive test for the two binary languages
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine.Bit.BoundedRun
open Primrec
open ShortLag (digits)

open Tapes
open scoped Classical

def accept (w : List Bool) : Bool :=
  if Canonical w then Recognize.algorithm (readPair w) else false

theorem accept_primitive : Primrec accept :=
  Primrec.ite canonical_primitive (primitive_algorithm.comp read_primitive) (Primrec.const false)

theorem accept_iff (w : List Bool) : accept w = true ↔ Language.Yes w := by
  constructor
  · intro h
    unfold accept at h
    split at h
    next e =>
      exact ⟨_,_,e.rebuild,(Recognize.algorithm_iff _).mp h⟩
    contradiction
  rintro ⟨A,B,rfl,h⟩
  rw [accept,if_pos (canonical_code _),read_code,Recognize.algorithm_iff]
  simpa only [records,decode_record] using h

theorem language_primitive : PrimrecPred Language.Yes :=
  (Primrec.eq.comp accept_primitive (Primrec.const true)).of_eq accept_iff

theorem shifts_primitive : PrimrecPred Language.Dynamical :=
  language_primitive.of_eq (fun w => (Language.dynamical_iff w).symm)

theorem accept_code (A B : WilliamsSSE.Square) :
    accept (stream (Binary.code (A,B))) = true ↔ SSE A B := by
  rw [accept_iff,Language.yes_stream,Binary.Format.positive_iff,Binary.Format.pair_code]
  exact and_iff_right (Binary.Format.valid_code _)

end WilliamsSSE.Paper.Machine.Bit.BoundedRun
end
