import Paper.SessionWordCheck
import Paper.FramedAccept

/-!
# The additive bound for the fixed-width certificate event
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit.OneProtocol
open Rates Binding Codec Protocol
open scoped Classical
open Game Encoding
open SSEID.Protocol.Wire.Framed
/-- A fresh verifier session uses the ordinary four choices. Its success
probability is compared with the certificate event on exactly the final
coin space used by the proved extraction bound. -/
theorem certificate_gap (p : Params) (g : Generator p) {A : Type}
    (C : Claimant p A) (y : Vec p.endpointBits) (a : A) :
    fresh C (publicOf p y) g a ≤
      avg (fun t : FinalTape p p.rounds =>
        hit (Certified p y
          ((typed C).extractWord (publicOf p y) g p.rounds a t))) +
      ((1/2:ℚ)^p.tau + (3/4:ℚ)^p.rounds) ∧
    (1/2:ℚ)^p.tau + (3/4:ℚ)^p.rounds < (1/2:ℚ)^p.lam := by
  refine ⟨?_,p.challenge_error⟩
  rw [fresh_eq,← Prover.final_law,← add_assoc]
  simp only [certified_iff]
  exact (typed C).finite_extraction (publicOf p y) g (unpack_fmt p _) p.rounds a

end SSEID.Circuit.OneProtocol
end
