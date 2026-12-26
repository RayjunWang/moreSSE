import Paper.FactorCertificate
import Paper.SessionGates

/-!
# Strict positivity, certificate correctness and size of the enrollment circuit
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit.Encoding
open Rates Binding Codec Protocol Game
open scoped Classical

/-- The public relation itself allows zero entries. Strict positivity holds
on every key generated from a seed, including the all-zero seed. -/
def Issued (p : Params) (x : Vec p.m) : Prop :=
  let y := publicBits p x
  let z := privateBits p x
  let v := Endpoint.unpack p ((endpoints p).symm y)
  Enrollment.wellFormed p.b v.1 ∧ Enrollment.wellFormed p.b v.2 ∧
  validBits p y z ∧ (certificate p z).length = 2*p.lam ∧
  WilliamsSSE.Checks.accepts (endpointsCode p y) (certificate p z) = true

theorem issued_seed (p : Params) (x : Vec p.m) : Issued p x := by
  have valid := correct p x
  refine ⟨?_,?_,valid,certificate_length p _,(checked_bits p _ _).mp valid⟩
  · unfold publicBits
    rw [Equiv.symm_apply_apply,Endpoint.unpack_pair]
    exact (Enrollment.keygen_correct p ((Codec.seed p).symm x)).1
  · unfold publicBits
    rw [Equiv.symm_apply_apply,Endpoint.unpack_pair]
    exact (Enrollment.keygen_correct p ((Codec.seed p).symm x)).2.1

/-- A single circuit family for the distribution in the enrollment lemma. -/
theorem enrollment_all :
    Gets (raw fun n => (level n).m) (Circuit.pair inputs words)
      (fun n x => (publicBits (level n) x, privateBits (level n) x)) ∧
    ∀ (p : Params) (x : Vec p.m), Issued p x :=
  ⟨key_size,issued_seed⟩

end SSEID.Circuit.Encoding
end
