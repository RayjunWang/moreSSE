import Paper.WordPacketCircuit

/-!
# Distributional security premise with only binary strings at the interface

The test accepts an encoded bounded word for the sampled key.
No comparison with the enrollment word is made.
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit.Encoding
open Rates Binding Codec Protocol Game
open scoped Classical

def publicBits (p : Params) (x : Vec p.m) : Vec p.endpointBits :=
  endpoints p (Endpoint.pair p ((Codec.seed p).symm x))

def validBits (p : Params) (y : Vec p.endpointBits) (z : Vec p.n) : Prop :=
  statement p (Endpoint.unpack p ((endpoints p).symm y)) (decodeWord p z)

def issuedBits (p : Params) {r : ℕ}
    (C : Vec p.endpointBits → Vec r → Vec p.n) : ℚ :=
  avg fun x : Vec p.m =>
    avg fun u : Vec r => hit (validBits p (publicBits p x) (C (publicBits p x) u))

def BitHypothesis : Prop :=
  ∀ w : ℕ → ℕ, Poly w →
    ∀ C : ∀ n, Vec (level n).endpointBits → Vec (w n) → Vec (level n).n,
      Gets (Circuit.pair (raw fun n => (level n).endpointBits) (raw w))
        (raw fun n => (level n).n) (fun n x => C n x.1 x.2) →
      Negligible (fun n => (issuedBits (level n) (C n) : ℝ))

theorem issued_bits (p : Params) {r : ℕ} (C : Vec p.endpointBits → Vec r → Vec p.n) :
    issuedBits p C =
      issued p (fun k u => decodeWord p (C (endpoints p k) u)) := by
  apply avg_equiv (Codec.seed p).symm
  intro x
  unfold publicBits validBits
  rw [Equiv.symm_apply_apply, Endpoint.unpack_pair]

theorem bits_enrollment (p : Params) (x : Vec p.m) :
    ∃ z, validBits p (publicBits p x) z := by
  let r := (Codec.seed p).symm x
  have hz := key_statement p r
  refine ⟨encodeWord p (Enrollment.witness p r) hz.2.1, ?_⟩
  unfold validBits publicBits
  rw [Equiv.symm_apply_apply, Endpoint.unpack_pair]
  erw [decode_encode]
  exact hz

theorem bit_enrollment_size :
    Gets (raw fun n => (level n).m) (raw fun n => (level n).endpointBits)
      (fun n => publicBits (level n)) :=
  (enrollment levels).fst.serialize (endpoints_layout level)

end SSEID.Circuit.Encoding
end
