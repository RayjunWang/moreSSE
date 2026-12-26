import Paper.BitExperiment

/-!
# The bit-string and structured formulations have the same assumption
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit.Encoding
open Rates Binding Codec Protocol Game
open scoped Classical

theorem to_bits (h : HardSSE) : BitHypothesis := by
  intro w hw C hC
  let f := fun n (k : Key (level n)) (r : Vec (w n)) =>
    decodeWord (level n) (C n (endpoints (level n) k) r)
  have e := Gets.input (Circuit.pair (pairBits level) (raw w))
  have hf : Gets (Circuit.pair (pairBits level) (raw w)) (wordBits level)
      (fun n x => f n x.1 x.2) :=
    decode_size (hC.comp ((e.fst.serialize (endpoints_layout level)).paired e.snd))
  simp only [issued_bits]
  exact h w hw f (fun _ _ _ => valid _ _) hf

theorem of_bits (h : BitHypothesis) : HardSSE := by
  intro w hw f hf hc
  let C := fun n (y : Vec (level n).endpointBits) (r : Vec (w n)) =>
    encodeWord (level n) (f n ((endpoints (level n)).symm y) r) (hf n _ _)
  have e := Gets.input (Circuit.pair (raw fun n => (level n).endpointBits) (raw w))
  have hC : Gets (Circuit.pair (raw fun n => (level n).endpointBits) (raw w))
      (raw fun n => (level n).n) (fun n x => C n x.1 x.2) :=
    encode_size (hc.comp ((e.fst.deserialize (endpoints_layout level)).paired e.snd))
      (fun n _ => hf n _ _)
  have hs := h w hw C hC
  simp only [issued_bits, C, decode_encode, Equiv.symm_apply_apply] at hs
  exact hs

theorem bit_iff : BitHypothesis ↔ HardSSE := ⟨of_bits, to_bits⟩

end SSEID.Circuit.Encoding
end
