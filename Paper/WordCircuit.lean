import Paper.SearchHypothesis

/-!
# Polynomial-size word procedure under the exact sampler assumption

The cost assumptions refer to the interactive adversary. They supply
no cost bound on training, extraction, or their composition.
-/

set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit
open Rates Codec Protocol Binding
open scoped Classical

variable {p : ℕ → Params}
abbrev Sessions (p : ℕ → Params) (s : ℕ → ℕ) := fun n => s n * (p n).rounds
abbrev Rounds (p : ℕ → Params) := fun n => (p n).rounds

def training (p : ℕ → Params) (s : ℕ → ℕ) : Ports (fun n => TrainingTape (p n) (s n)) :=
  tape (Sessions p s) (batch p (Rounds p))

def wordTape (p : ℕ → Params) (s : ℕ → ℕ) {B : ℕ → Type} (R : Ports B) :
    Ports (fun n => WordTape (p n) (s n) (B n)) :=
  Circuit.pair R (Circuit.pair (training p s) (finalCoins p (Rounds p)))

theorem Fair.word {B : ℕ → Type} {R : Ports B} (h : Fair R)
    (hp : Scale p) {s : ℕ → ℕ} (hs : Poly s) :
    Fair (wordTape p s R) :=
  h.product (((hp.fair_batch hp.rounds).table (hs.mul hp.rounds)).product
    (hp.fair_final hp.rounds))

/-- The quantifiers over inputs in these definitions express ordinary
closure under wiring. In particular one can choose the input wires on
the entire domain of formatted keys and encoded states. -/
structure ActiveCost (E : ∀ n, Attempt (p n))
    (Q : Ports fun n => (E n).A) (R : Ports fun n => (E n).R) : Prop where
  narrow : Narrow Q
  fair : Fair R
  init : Gets (Circuit.pair (pairBits p) R) Q
    (fun n x => (E n).init (Endpoint.unpack (p n) x.1) x.2)
  plan : ∀ {X : ℕ → Type} {S : Ports X} {P : ∀ n, X n → Public (p n)},
    Gets S (pub p) P → (∀ n x, format (p n) (P n x)) →
    ReadsPlan S p Q (fun n x => (E n).C.train (P n x))
  finalStage : ∀ {X : ℕ → Type} {S : Ports X} {P : ∀ n, X n → Public (p n)},
    Gets S (pub p) P → (∀ n x, format (p n) (P n x)) →
    ReadsProver S p Q (fun n x => (E n).C.finalStage (P n x))

namespace ActiveCost
variable {E : ∀ n, Attempt (p n)}
variable {Q : Ports fun n => (E n).A} {R : Ports fun n => (E n).R}
variable {s : ℕ → ℕ} {G : ∀ n, Generator (p n)}

theorem inhabitants (E : ∀ n, Attempt (p n)) : ∀ n, Nonempty (E n).A :=
  fun n => ⟨(E n).init 0 (Classical.choice (E n).inh)⟩

theorem word_size (H : ActiveCost E Q R) (hp : Scale p) (hs : Poly s) (hG : GenSize p G) :
    Gets (Circuit.pair (pairBits p) (wordTape p s R)) (opt (wordBits p))
      (fun n x => (E n).C.wordProcedure (G n) (s n) (E n).init
        (Endpoint.unpack (p n) x.1) x.2) := by
  have : ∀ n, Nonempty (E n).A := inhabitants E
  have h := Gets.input (Circuit.pair (pairBits p) (wordTape p s R))
  have hk := h.fst.unpack hp
  have ht := h.snd
  have hi := H.init.comp (h.fst.paired ht.fst)
  have hv := H.plan hk (fun _ _ => unpack_fmt _ _)
  have hc := H.finalStage hk (fun _ _ => unpack_fmt _ _)
  have hL := hv.learn hp hG hk (fun _ _ => unpack_fmt _ _) H.narrow
    hp.rounds (hs.mul hp.rounds) ht.snd.fst hi
  unfold Adversary.wordProcedure
  apply hL.bind H.narrow (hp.narrow_factors hp.b)
  intro a ha
  exact hc.extractFinal H.narrow hp hG hk (fun _ _ => unpack_fmt _ _) hp.rounds hp.b
    ht.snd.snd ha

end ActiveCost

theorem HardSSE.word {E : ∀ n, Attempt (level n)}
    {Q : Ports fun n => (E n).A} {R : Ports fun n => (E n).R}
    {s : ℕ → ℕ} {G : ∀ n, Generator (level n)}
    (H : HardSSE) (h : ActiveCost E Q R) (hs : Poly s) (hG : GenSize level G) :
    Negligible (fun n => (Adversary.publicSuccess (level n)
      ((E n).C.wordProcedure (G n) (s n) (E n).init) : ℝ)) :=
  H.answers (h.fair.word levels hs) _ (h.word_size levels hs hG)

end SSEID.Circuit
end
