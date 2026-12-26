import Paper.HonestCircuit
import Paper.OneBit

/-!
# Conditional identification

The generator is obtained from the padded enrollment map by the
proved one-bit theorem. The final result is conditional on the
specified distributional witness assumption.
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit
open Rates Binding Codec Protocol Game
open scoped Classical

def OneBitTheorem : Prop :=
  ∀ f : ∀ n, Vec n → Vec n, OneWay f →
    ∃ g : ∀ n, BitGen (level n), OneSize level g ∧ Secure g

structure Identification (G : ∀ n, Generator (level n)) : Prop where
  size : GenSize level G
  enrollment : Gets (raw (fun n => (level n).m)) (Circuit.pair (pairBits level) (wordBits level))
    (fun n x =>
      let r := (Codec.seed (level n)).symm x
      (Endpoint.pair (level n) r, Enrollment.witness (level n) r))
  complete : ∀ n (P : Public (level n)) (z : Word (level n)) (h : statement (level n) P z)
      (t : ℕ → Coins (level n)),
    (Protocol.Wire.participant (level n) P (G n) (encode (level n) z h.2.1) t).session
      P (G n) (level n).rounds (0,0) = 1
  extract : ∀ n (A : Type) (C : Prover (level n) A) (P : Public (level n)),
    format (level n) P → ∀ a,
    C.session P (G n) (level n).rounds a ≤ C.sessionWord P (G n) (level n).rounds a +
      knowledgeError (level n)
  error : ∀ n, knowledgeError (level n) < (1/2:ℚ)^(level n).lam
  privateLearning : ∀ (s : ℕ → ℕ), Poly s →
    ∀ (E : ∀ n, Learning (level n))
      (Q : Ports fun n => (E n).A) (R : Ports fun n => (E n).R),
    LearningCost E Q R →
    Fair (Circuit.pair R (training level s)) ∧
    Gets (Circuit.pair R (training level s)) (opt Q)
      (fun n => (E n).simulate (G n) (s n)) ∧
    Negligible (fun n => ((E n).diff (G n) (s n) : ℝ))
  active : ∀ (s : ℕ → ℕ), Poly s →
    ∀ (E : ∀ n, Attempt (level n))
      (Q : Ports fun n => (E n).A) (R : Ports fun n => (E n).R),
    ActiveCost E Q R →
    Negligible (fun n => ((E n).win (G n) (s n) : ℝ))

theorem from_generator (hw : HardSSE) {g : ∀ n, BitGen (level n)}
    (hg : OneSize level g) (hs : Secure g) :
    Identification (expanded g) where
  size := hg.stretch levels
  enrollment := enrollment levels
  complete := fun n P z h t => Protocol.Wire.perfect _ P _ z h t
  extract := by
    intro n A C P h a
    rw [knowledgeError, ← add_assoc]
    exact C.extraction_gap P _ h _ a
  error := fun n => knowledgeError_lt _
  privateLearning := fun _ hm _ _ _ h => sequential_privacy hg hs hm h
  active := fun _ hm _ _ _ h => active_security hw hg hs hm h

theorem oneBitTheorem : OneBitTheorem := Hill.one_bit

theorem identification (hw : HardSSE) :
    ∃ G, Identification G := by
  obtain ⟨g,hg,hs⟩ := oneBitTheorem Endpoint.family hw.oneWay
  exact ⟨expanded g,from_generator hw hg hs⟩

end SSEID.Circuit
end
