import Paper.SessionGates
import Paper.PublicPrivacy
import Paper.KeyLaw

/-!
# Identification in binary encodings under the sole stated assumption
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit.Encoding
open Rates Binding Codec Protocol Game
open scoped Classical

structure Result (G : ∀ n, Generator (level n)) : Prop where
  identification : Identification G
  auxiliary : Privacy.AuxiliaryPrivacy G
  key : Gets (raw fun n => (level n).m) (Circuit.pair inputs words)
    (fun n x => (publicBits (level n) x, privateBits (level n) x))
  valid : ∀ n (x : Vec (level n).m),
    validBits (level n) (publicBits (level n) x) (privateBits (level n) x)
  exchange : Gets devices outcomes (fun n x => channel (level n) (G n) x.1 x.2.1 x.2.2)
  verifier : Test (Circuit.pair inputs outcomes) (fun n x => accepts (level n) (G n) x.1 x.2)
  perfect : ∀ n a z, validBits (level n) a z → ∀ r,
    accepts (level n) (G n) a (channel (level n) (G n) a z r)

theorem result (hw : BitHypothesis) : ∃ G, Result G := by
  obtain ⟨G,h,hz⟩ := Privacy.identification_auxiliary (of_bits hw)
  exact ⟨G,h,hz,key_size,fun n => correct (level n),exchange_size h.size,
    verifier_size h.size,fun n => completeness (level n) (G n)⟩

end SSEID.Circuit.Encoding
end
