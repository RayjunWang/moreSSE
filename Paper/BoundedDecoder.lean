import Paper.BoundedRecords
import Paper.BoundedWrite
import Paper.FormatBits

/-!
# Reconstructing an accepted bit string, including its length field
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine.Bit.BoundedRun
open Primrec
open ShortLag (digits)

open Tapes

theorem value_primitive : Primrec evalBits := by
  have a : Primrec Bool.toNat :=
    (Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).of_eq
      (fun b => by cases b <;> rfl)
  exact list_foldl (h := fun _ p => top p.2 p.1) Primrec.id (Primrec.const 0)
    (nat_add.comp (nat_mul.comp (Primrec.const 2) (fst.comp snd))
      (a.comp (snd.comp snd))).to₂

def readPair (w : List Bool) := records (Binary.Format.pair (evalBits w))

theorem read_primitive : Primrec readPair := records_primitive.comp value_primitive

theorem read_code (u : Binary.Instances) :
    readPair (stream (Binary.code u)) = records u := by
  rw [readPair,(stream_word _).1,Binary.Format.pair_code]

theorem input_records (u : Binary.Instances) : input (records u) = Binary.code u := by
  simp only [input,records,decode_record]

def Canonical (w : List Bool) : Prop :=
  w.head? = some true ∧ input (readPair w) = evalBits w

theorem canonical_primitive : PrimrecPred Canonical :=
  (Primrec.eq.comp list_head? (Primrec.const (some true))).and
    (Primrec.eq.comp (input_primitive.comp read_primitive) value_primitive)

theorem canonical_code (u : Binary.Instances) : Canonical (stream (Binary.code u)) := by
  rw [Canonical,read_code,input_records,(stream_word _).1]
  exact ⟨Language.start_bit (Nat.ne_of_gt ((by positivity :
    0 < 2^Binary.size u).trans_le (Binary.bounds u).1)),rfl⟩

theorem Canonical.rebuild {w : List Bool} (h : Canonical w) :
    stream (input (readPair w)) = w := by
  rw [h.2]
  obtain ⟨x,_,rfl⟩ := Language.from_bits h.1
  rw [(stream_word _).1]

end WilliamsSSE.Paper.Machine.Bit.BoundedRun
end
