import Paper.FactorCertificate
import Paper.SessionPacket

/-!
# The fixed-width success event for the original matrix checker
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit.OneProtocol
open Rates Binding Codec Protocol
open scoped Classical
open Game Encoding
/-- Check the decoded list of rectangular factors, including both endpoints. -/
def Checked (p : Params) (y : Vec p.endpointBits) (w : Vec p.n) : Prop :=
  WilliamsSSE.Checks.accepts (endpointsCode p y) (certificate p w) = true

theorem matrix_word (p : Params) (y : Vec p.endpointBits) (w : Vec p.n) :
    Checked p y w ↔
      (certificate p w).length = 2*p.lam ∧
      WilliamsSSE.ValidWord (WilliamsSSE.decode (endpointsCode p y).1)
        (WilliamsSSE.decode (endpointsCode p y).2) (certificate p w) := by
  unfold Checked
  rw [WilliamsSSE.Checks.accepts_iff]
  exact ⟨fun h => ⟨certificate_length p w,h⟩, And.right⟩

theorem decoded_injective (p : Params) : Function.Injective (decodeWord p) := by
  intro w z h
  apply (bounded p).symm.injective
  exact Subtype.ext h

/-- Uniqueness concerns the encoding of this answer. Other answers may
give other valid words with the same endpoints. -/
def Certified (p : Params) (y : Vec p.endpointBits) (a : Answer p) : Prop :=
  ∃! w : Vec p.n, a = some (decodeWord p w) ∧ Checked p y w

theorem certified_iff (p : Params) (y : Vec p.endpointBits) (a : Answer p) :
    Certified p y a ↔ output (publicOf p y) a := by
  constructor
  · rintro ⟨w,⟨e,hw⟩,_⟩
    exact ⟨_,e,(checked_bits p y w).mpr hw⟩
  · rintro ⟨z,e,h⟩
    have hz : validWidth p z := h.2.1
    let w := encodeWord p z hz
    have hw : decodeWord p w = z := decode_encode p z hz
    have ok : validBits p y w := by
      change statement p (publicOf p y) (decodeWord p w)
      exact hw.symm ▸ h
    refine ⟨w,⟨e.trans (congrArg some hw.symm),(checked_bits p y w).mp ok⟩,?_⟩
    rintro v ⟨f,_⟩
    exact decoded_injective p ((Option.some.inj (f.symm.trans e)).trans hw.symm)

end SSEID.Circuit.OneProtocol
end
