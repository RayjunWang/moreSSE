import Paper.Round

/-!
# Immediate-response extraction against a stateful prover

The initial state includes the prover's tape. At a fixed prefix each branch
has an immediate reply and an updated private state, or aborts. Every branch
refers to the same prefix, while only the main challenge advances the state.
-/
set_option autoImplicit false

namespace SSEID.Protocol
open Codec Game Binding
noncomputable section
open scoped Classical

structure Prover (p : Params) (A : Type) where
  start : VerifierString p → A → A
  send : A → Option (Message p)
  answer : A → Fin 4 → Option (Reply p × A)

namespace Prover
variable {p : Params} {A : Type} (C : Prover p A)
variable (P : Public p) (G : Generator p) (D : VerifierString p)

def accepted (a : A) (e : Fin 4) : Option (Reply p × A) :=
  match C.send a, C.answer a e with
  | some m, some t => if checks p P G D m (position e) t.1 then some t else none
  | _, _ => none

def passes (a : A) (e : Fin 4) : Bool := (C.accepted P G D a e).isSome

theorem success_spec (a : A) (e : Fin 4) (h : C.passes P G D a e = true) :
    ∃ m, C.send a = some m ∧
      checks p P G D m (position e) ((C.accepted P G D a e).get h).1 := by
  obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp
    (show (C.accepted P G D a e).isSome from h)
  rw [Option.get_of_eq_some h ht]
  unfold accepted at ht
  split at ht
  next m t' hm _ =>
    split at ht
    next hc => exact ⟨m,hm,Option.some.inj ht ▸ hc⟩
    next => contradiction
  next => contradiction

/-- Select the raw encoding 0 when available, and 3 otherwise. -/
def zeroBranch (a : A) : Fin 4 := if C.passes P G D a 0 then 0 else 3

theorem zero_ok (a : A) (h : covers (C.passes P G D a)) :
    C.passes P G D a (C.zeroBranch P G D a) = true := by
  unfold zeroBranch
  split
  · assumption
  · exact h.1.resolve_left (by assumption)

theorem zero_position (a : A) : position (C.zeroBranch P G D a) = .first := by
  unfold zeroBranch
  split <;> decide

def candidate (a : A) (h : covers (C.passes P G D a)) : Factors p.d p.h :=
  recover p ((C.accepted P G D a (C.zeroBranch P G D a)).get
    (C.zero_ok P G D a h)).1
    ((C.accepted P G D a 1).get h.2.1).1
    ((C.accepted P G D a 2).get h.2.2).1

theorem candidate_valid (hp : format p P) (hD : ¬Bad p.viewBits G D)
    (a : A) (h : covers (C.passes P G D a)) :
    statement p P (C.candidate P G D a h) := by
  obtain ⟨m,he,ha⟩ := C.success_spec P G D a _ (C.zero_ok P G D a h)
  obtain ⟨n,hf,hb⟩ := C.success_spec P G D a 1 h.2.1
  obtain ⟨o,hk,hc⟩ := C.success_spec P G D a 2 h.2.2
  have hmn := Option.some.inj (hf.symm.trans he)
  have hmo := Option.some.inj (hk.symm.trans he)
  subst n o
  rw [zero_position] at ha
  exact three_checks p P G D hp hD m _ _ _ ha hb hc

/-- Abort or a failed response contributes zero to a continuation test. -/
def branch (a : A) (K : A → ℚ) (e : Fin 4) : ℚ :=
  match C.accepted P G D a e with
  | some t => K t.2
  | none => 0

def accept : ℕ → A → ℚ
  | 0 => fun _ => 1
  | j+1 => fun a => avg (C.branch P G D a (accept j))

/-- Success probability of the extractor that stops at a covered prefix,
validates the candidate, and otherwise follows an independent main challenge. -/
def extract : ℕ → A → ℚ
  | 0 => fun _ => 0
  | j+1 => fun a =>
    if h : covers (C.passes P G D a) then hit (statement p P (C.candidate P G D a h))
    else avg (C.branch P G D a (extract j))

theorem branch_test (a : A) (K : A → ℚ) (h : test K) :
    test (C.branch P G D a K) := by
  intro e
  unfold branch
  split
  · exact h _
  · exact ⟨le_rfl,zero_le_one⟩

theorem accept_test (j : ℕ) : test (C.accept P G D j) := by
  induction j with
  | zero => exact fun _ => ⟨zero_le_one,le_rfl⟩
  | succ j ih => exact fun a => avg_range (C.branch_test P G D a _ ih)

theorem extract_test (j : ℕ) : test (C.extract P G D j) := by
  induction j with
  | zero => exact fun _ => ⟨le_rfl,zero_le_one⟩
  | succ j ih =>
    intro a
    simp only [extract]
    split
    · exact hit_bounds _
    · exact avg_range (C.branch_test P G D a _ ih)

private theorem missing_prob (f : Fin 4 → Bool) (hf : ¬covers f) :
    avg (fun e => if f e then (1:ℚ) else 0) ≤ 3/4 := by
  rw [avg_value, Fintype.card_fin]
  have ht := pass_bound f hf
  have hh : (∑ e, if f e then (1:ℚ) else 0) ≤ (3:ℚ) := by exact_mod_cast ht
  push_cast
  exact div_le_div_of_nonneg_right hh (by norm_num)

theorem uncovered (hp : format p P) (hD : ¬Bad p.viewBits G D) (j : ℕ) (a : A) :
    C.accept P G D j a ≤ C.extract P G D j a + (3/4:ℚ)^j := by
  induction j generalizing a with
  | zero => simp only [accept,extract,pow_zero,zero_add,le_refl]
  | succ j ih =>
    by_cases hc : covers (C.passes P G D a)
    · have he : C.extract P G D (j+1) a = 1 := by
        simp only [extract,dif_pos hc,hit_pos (C.candidate_valid P G D hp hD a hc)]
      rw [he]
      exact (C.accept_test P G D _ a).2.trans (le_add_of_nonneg_right (by positivity))
    · let f (e : Fin 4) : ℚ := if C.passes P G D a e then 1 else 0
      have hstep (e : Fin 4) :
          C.branch P G D a (C.accept P G D j) e ≤ C.branch P G D a (C.extract P G D j) e +
          (3/4:ℚ)^j * f e := by
        unfold branch f passes
        cases C.accepted P G D a e with
        | none => simp
        | some t => simpa using ih t.2
      have hh := avg_le hstep
      rw [avg_add,avg_mul] at hh
      simp only [accept,extract,dif_neg hc,pow_succ]
      exact hh.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (missing_prob _ hc) (by positivity)))

def session (j : ℕ) (a : A) : ℚ :=
  avg (fun d => C.accept P G d j (C.start d a))

def sessionWord (j : ℕ) (a : A) : ℚ :=
  avg (fun d => C.extract P G d j (C.start d a))

theorem session_test (j : ℕ) : test (C.session P G j) :=
  fun a => avg_range (fun d => C.accept_test P G d j (C.start d a))

theorem word_test (j : ℕ) : test (C.sessionWord P G j) :=
  fun a => avg_range (fun d => C.extract_test P G d j (C.start d a))

/-- Equation (22.11), with the counting bound charged once for the session. -/
theorem extraction_gap (hp : format p P) (j : ℕ) (a : A) :
    C.session P G j a ≤ C.sessionWord P G j a + (1/2:ℚ)^p.tau + (3/4:ℚ)^j := by
  have hD (d : VerifierString p) :
      C.accept P G d j (C.start d a) ≤
      C.extract P G d j (C.start d a) + hit (Bad p.viewBits G d) + (3/4:ℚ)^j := by
    by_cases h : Bad p.viewBits G d
    · rw [hit_pos h]
      exact (C.accept_test P G d j _).2.trans
        ((le_add_of_nonneg_left (C.extract_test P G d j _).1).trans
          (le_add_of_nonneg_right (by positivity)))
    · rw [hit_neg h,add_zero]
      exact C.uncovered P G d hp h j _
  have h := avg_le hD
  rw [avg_add,avg_add,avg_const] at h
  exact h.trans (add_le_add (add_le_add le_rfl (session_binding p G).le) le_rfl)

end Prover
end
end SSEID.Protocol
