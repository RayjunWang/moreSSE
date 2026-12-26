import Paper.Knowledge
import Paper.Pair

/-!
# Message widths and perfect completeness

Every well-sized field is decoded bijectively. A reader can reject an
incorrect length before using the equivalences. The final two theorems
give acceptance of the whole encoded transcript and probability one in
the stateful verifier experiment.
-/
set_option autoImplicit false
namespace SSEID.Protocol.Wire
open Binding Codec Game
open scoped Classical

def triple {A : Type} {b : ℕ} (e : A ≃ Vec b) : Trio A ≃ Vec (3*b) :=
  castWidth (join e (join e e)) (by ring)

variable (p : Params)

def mask : Mask p ≃ Vec (p.q*p.w) := block (gates p) (residue p.w)
def share : Share p ≃ Vec (p.n*p.w) := block (index p) (residue p.w)

def coins : Coins p ≃ Vec p.proverCoins :=
  castWidth
    (join (join (join (share p) (share p)) (triple (mask p)))
      (triple (Equiv.refl (Seed p)))) (by unfold Params.proverCoins; ring)

def opening : Opening p ≃ Vec (p.viewBits+p.tau) :=
  join (view p) (Equiv.refl (Seed p))

def first : Message p ≃ Vec (3*p.k + 3*p.q*p.w) :=
  castWidth (join (triple (Equiv.refl (Pad p))) (triple (mask p))) (by ring)

def challenge : Fin 4 ≃ Vec 2 := field 2

def reply : Reply p ≃ Vec (2*(p.viewBits+p.tau)) :=
  castWidth (join (opening p) (opening p)) (by ring)

abbrev Packet := Message p × Fin 4 × Reply p
abbrev Transcript := VerifierString p × (Fin p.rounds → Packet p)

def transcript : Transcript p ≃ Vec p.sessionBits :=
  castWidth (join (Equiv.refl (VerifierString p)) (fields p.rounds
    (join (first p) (join challenge (reply p))))) (by unfold Params.sessionBits; ring)

theorem bits : Nat.card (Transcript p) = 2 ^ p.sessionBits := by
  rw [Nat.card_congr (transcript p), Nat.card_eq_fintype_card, vec_card]

theorem coins_uniform (T : Coins p → ℚ) :
    avg (fun u => T ((coins p).symm u)) = avg T :=
  avg_equiv (coins p).symm _ _ (fun _ => rfl)

noncomputable section
variable (P : Public p) (G : Generator p) (D : VerifierString p)
variable (z : Factors p.d p.h) (hz : statement p P z)

def verifies (u : Vec p.sessionBits) : Prop :=
  let t := (transcript p).symm u
  format p P ∧ ∀ i,
    checks p P G t.1 (t.2 i).1 (position (t.2 i).2.1) (t.2 i).2.2

def exchange (x : Share p) (c : Fin p.rounds → Coins p) (e : Fin p.rounds → Fin 4) :
    Vec p.sessionBits :=
  transcript p (D, fun i =>
    let a := honest p P G D x (position (e i)) (c i)
    (a.1, e i, a.2))

theorem verifies_exchange (c : Fin p.rounds → Coins p) (e : Fin p.rounds → Fin 4) :
    verifies p P G (exchange p P G D (encode p z hz.2.1) c e) := by
  simp only [verifies,exchange,Equiv.symm_apply_apply]
  exact ⟨hz.1, fun i => completeness_word p P G D z hz (c i) (e i)⟩

/-- A tape is fixed before the run. Only the initial segment of length
equal to the number of rounds is read. -/
def participant (x : Share p) (tape : ℕ → Coins p) :
    Prover p (VerifierString p × ℕ) where
  start d _ := (d,0)
  send a := some (message p P G a.1 (openings p x (tape a.2)))
  answer a e := some (select (position e) (openings p x (tape a.2)),(a.1,a.2+1))

theorem accept_all (tape : ℕ → Coins p) (j i : ℕ) :
    (participant p P G (encode p z hz.2.1) tape).accept P G D j (D,i) = 1 := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    rw [Prover.accept]
    refine (avg_congr (g:=fun _ => 1) ?_).trans (avg_const _)
    intro e
    have hv := completeness_word p P G D z hz (tape i) e
    simp only [honest] at hv
    simp only [Prover.branch,Prover.accepted,participant,if_pos hv]
    exact ih _

theorem perfect (tape : ℕ → Coins p) :
    (participant p P G (encode p z hz.2.1) tape).session P G p.rounds (0,0) = 1 := by
  refine (avg_congr (g:=fun _ => 1) ?_).trans (avg_const _)
  exact fun d => accept_all p P G d z hz tape _ 0

end
end SSEID.Protocol.Wire
