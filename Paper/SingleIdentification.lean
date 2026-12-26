import Paper.SessionPremise
import Paper.SessionGuarantees

/-!
# Theorem 22.1 for one generator and the matrix certificate checker
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit.OneProtocol
open Rates Binding Codec Protocol
open scoped Classical
open Game Encoding
open SSEID.Protocol.Wire.Framed
/-- The same nonuniform family is used throughout. Enrollment
and perfect completeness use the same certificate event as the premise. -/
structure Guarantees (G : ∀ n, Generator (level n)) : Prop where
  circuits : Encoding.Result G
  enrollment : ∀ n (x : Vec (level n).m),
    Checked (level n) (publicBits (level n) x) (privateBits (level n) x)
  complete : ∀ n y w, Checked (level n) y w → ∀ r,
    Encoding.accepts (level n) (G n) y (channel (level n) (G n) y w r)
  privacy : FullPrivacy G
  active : Active G
  extraction : ∀ n {A : Type} (C : Claimant (level n) A) (y : Vec (level n).endpointBits) (a : A),
    let p := level n
    fresh C (publicOf p y) (G n) a ≤
      avg (fun t : FinalTape p p.rounds =>
        hit (Certified p y ((typed C).extractWord (publicOf p y) (G n) p.rounds a t))) +
        ((1/2:ℚ)^p.tau + (3/4:ℚ)^p.rounds) ∧
    (1/2:ℚ)^p.tau + (3/4:ℚ)^p.rounds < (1/2:ℚ)^p.lam

theorem identification (h : BitHypothesis) : ∃ G, Guarantees G := by
  obtain ⟨G,hg,ha⟩ := Messages.identification h
  refine ⟨G,hg,?_,?_,full_privacy hg,ha,?_⟩
  · intro n x
    exact (checked_bits _ _ _).mp (hg.valid n x)
  · intro n y w hw
    exact hg.perfect n y w ((checked_bits _ _ _).mpr hw)
  · intro n A C y a
    exact certificate_gap _ _ C y a

theorem checked_identification (h : Premise) : ∃ G, Guarantees G :=
  identification (premise_iff.mp h)

end SSEID.Circuit.OneProtocol
end
