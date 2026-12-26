import Paper.Tapes

/-!
# Public-input witness procedure with explicit random coins

The same prefix state is used for all four immediate replies.
A covered prefix outputs the reconstructed word. Otherwise only the
main branch continues. There is no test for a bad verifier string.
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Protocol
open Codec Game Binding
open scoped Classical
variable {p : Params} {A : Type}

abbrev FinalTape (p : Params) (j : ℕ) := VerifierString p × (Fin j → Fin 4)
abbrev Answer (p : Params) := Option (Factors p.d p.h)

def result (P : Public p) : Answer p → ℚ :=
  payoff (fun w => hit (statement p P w)) 0

def output (P : Public p) (y : Answer p) := ∃ w, y = some w ∧ statement p P w

theorem result_eq (P : Public p) (y : Answer p) : result P y = hit (output P y) := by
  cases y <;> simp [output,result,payoff,hit]

namespace Prover
variable (C : Prover p A) (P : Public p) (G : Generator p) (D : VerifierString p)

def finish : (j : ℕ) → (Fin j → Fin 4) → A → Bool
  | 0, _, _ => true
  | j+1, t, a =>
    match C.accepted P G D a (t 0) with
    | none => false
    | some k => finish j (fun i => t i.succ) k.2

def obtainWord : (j : ℕ) → (Fin j → Fin 4) → A → Answer p
  | 0, _, _ => none
  | j+1, t, a =>
    if h : covers (C.passes P G D a) then some (C.candidate P G D a h)
    else
      match C.accepted P G D a (t 0) with
      | none => none
      | some k => obtainWord j (fun i => t i.succ) k.2

theorem finish_law (j : ℕ) (a : A) :
    avg (fun t => hit (C.finish P G D j t a = true)) = C.accept P G D j a := by
  induction j generalizing a with
  | zero => simp [finish,accept,hit,avg_const]
  | succ j ih =>
    rw [tape_mean]
    simp only [accept,finish,Fin.cons_zero,Fin.cons_succ]
    apply avg_congr
    intro e
    rw [branch]
    cases C.accepted P G D a e with
    | none => simp [hit,avg_const]
    | some t => exact ih _

theorem obtain_law (j : ℕ) (a : A) :
    avg (fun t => result P (C.obtainWord P G D j t a)) = C.extract P G D j a := by
  induction j generalizing a with
  | zero => simp [obtainWord,extract,result,payoff,avg_const]
  | succ j ih =>
    rw [tape_mean]
    by_cases h : covers (C.passes P G D a)
    · simp only [obtainWord,extract,dif_pos h,avg_const,result,payoff]
    · simp only [obtainWord,extract,dif_neg h,Fin.cons_zero,Fin.cons_succ]
      apply avg_congr
      intro e
      rw [branch]
      cases C.accepted P G D a e with
      | none => exact avg_const _
      | some t => exact ih _

def finalCheck (j : ℕ) (a : A) (t : FinalTape p j) :=
  C.finish P G t.1 j t.2 (C.start t.1 a)

def extractWord (j : ℕ) (a : A) (t : FinalTape p j) :=
  C.obtainWord P G t.1 j t.2 (C.start t.1 a)

theorem final_law (j : ℕ) (a : A) :
    avg (fun t => hit (C.finalCheck P G j a t = true)) = C.session P G j a := by
  rw [avg_pair,session]
  exact avg_congr fun d => C.finish_law P G d j (C.start d a)

theorem extract_law (j : ℕ) (a : A) :
    avg (fun t => result P (C.extractWord P G j a t)) = C.sessionWord P G j a := by
  rw [avg_pair,sessionWord]
  exact avg_congr fun d => C.obtain_law P G d j (C.start d a)

theorem finite_extraction (hp : format p P) (j : ℕ) (a : A) :
    avg (fun t => hit (C.finalCheck P G j a t = true)) ≤
      avg (fun t => hit (output P (C.extractWord P G j a t))) +
        (1/2:ℚ)^p.tau + (3/4:ℚ)^j := by
  simp only [← result_eq,final_law,extract_law]
  exact C.extraction_gap P G hp j a

end Prover
end SSEID.Protocol
end
