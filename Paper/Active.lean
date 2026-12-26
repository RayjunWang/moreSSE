import Paper.Knowledge
import Paper.Sequential

/-!
# Finite active identification bound

The two phases share the state that survives learning. Final verification
uses fresh coins. The reduction receives public endpoints only. The actual
witness is used solely by the real training experiment and the proof tests.
-/
set_option autoImplicit false

namespace SSEID.Protocol
open Game Codec Binding
noncomputable section
open scoped Classical

variable {p : Params} {A : Type}

theorem Node.simulate_le (v : Node p A) (P : Public p) (G : Generator p)
    (T U : A → ℚ) (e : ℚ) (he : 0 ≤ e) (h : ∀ a, T a ≤ U a + e) (cap : ℕ) :
    v.simulate P G T 0 cap ≤ v.simulate P G U 0 cap + e := by
  induction cap with
  | zero => simpa only [simulate,zero_add] using he
  | succ j ih =>
    let f (T : A → ℚ) (g : Fin 4) (c : Coins p) :=
      v.trialPay T (v.simulate P G T 0 j) g (simulated p P G v.D (position g) c)
    have hpay (g : Fin 4) (c : Coins p) : f T g c ≤ f U g c + e := by
      unfold f Node.trialPay
      split
      · exact h _
      · exact ih
    have hg (g : Fin 4) : avg (f T g) ≤ avg (f U g) + e := by
      have hh := avg_le (hpay g)
      rwa [avg_add,avg_const] at hh
    have hh := avg_le hg
    rw [avg_add,avg_const] at hh
    exact hh

theorem Plan.simulated_le (V : Plan p A) (P : Public p) (G : Generator p)
    (T U : A → ℚ) (e : ℚ) (he : 0 ≤ e) (h : ∀ a, T a ≤ U a + e)
    (cap n : ℕ) (a : A) :
    V.simulated P G T 0 cap n a ≤ V.simulated P G U 0 cap n a + e := by
  induction n generalizing a with
  | zero => exact h _
  | succ n ih =>
    simp only [Plan.simulated]
    cases V.step a with
    | inl a' => exact ih a'
    | inr v => exact v.simulate_le P G _ _ e he ih cap

def knowledgeError (p : Params) : ℚ := (1/2:ℚ)^p.tau + (3/4:ℚ)^p.rounds

theorem knowledgeError_lt (p : Params) : knowledgeError p < (1/2:ℚ)^p.lam :=
  p.challenge_error

def activeError (p : Params) (s : ℕ) (eps : ℚ) : ℚ :=
  (1/2:ℚ)^p.tau + (1+s*(p.rounds:ℚ))*(3/4:ℚ)^p.rounds +
      2*s*(p.rounds:ℚ)^2*eps

theorem activeError_mono (p : Params) (s : ℕ) : Monotone (activeError p s) := by
  intro a b hab
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hab (by positivity))

structure Adversary (p : Params) (A : Type) where
  train : Public p → Plan p A
  finalStage : Public p → Prover p A

namespace Adversary

variable (C : Adversary p A) (G : Generator p) (s : ℕ)

def finalTest (P : Public p) := (C.finalStage P).session P G p.rounds

def realSuccess (P : Public p) (x : Share p) (a : A) :=
  (C.train P).real P G x (C.finalTest G P) (s*p.rounds) a

/-- Probability of a validated output from simulated training and extraction.
No secret argument occurs in this function. -/
def wordSuccess (P : Public p) (a : A) :=
  (C.train P).simulated P G ((C.finalStage P).sessionWord P G p.rounds)
    0 p.rounds (s*p.rounds) a

variable [Fintype A]

def padLoss (P : Public p) (x : Share p) :=
  (C.train P).epsilon P G x (C.finalTest G P) 0 p.rounds (s*p.rounds)

private theorem arithmetic (w d u v : ℚ) (r s : ℕ) :
    w + (d+u) + (s*(r:ℚ)*u + 2*s*(r:ℚ)^2*v) =
      w + (d+(1+s*(r:ℚ))*u + 2*s*(r:ℚ)^2*v) := by ring

theorem per_key (P : Public p) (hp : format p P) (x : Share p) (hx : F p P x = 0)
    (a : A) :
    C.realSuccess G s P x a ≤ C.wordSuccess G s P a +
      activeError p s (C.padLoss G s P x) := by
  let v := C.train P
  let c := C.finalStage P
  have h := v.simulation_gap P G x hx (C.finalTest G P)
    (c.session_test P G _) 0 ⟨le_rfl,zero_le_one⟩ s a
  have hh := (abs_le.mp h).2
  have ht : ∀ b, c.session P G p.rounds b ≤ c.sessionWord P G p.rounds b +
      knowledgeError p := fun b => by
    rw [knowledgeError, ← add_assoc]
    exact c.extraction_gap P G hp _ b
  have hw := v.simulated_le P G _ _ (knowledgeError p)
    (by unfold knowledgeError; positivity) ht p.rounds (s*p.rounds) a
  have hr := (sub_le_iff_le_add'.mp hh).trans (add_le_add hw le_rfl)
  exact hr.trans_eq (arithmetic _ _ _ _ _ _)

def publicKey (p : Params) (r : Enrollment.Seed p) : Public p :=
  (Enrollment.first p r,Enrollment.last p r)

def secret (p : Params) (r : Enrollment.Seed p) : Share p :=
  encode p (Enrollment.witness p r) (key_statement p r).2.1

def epsilon : ℚ :=
  peak (fun r : Enrollment.Seed p => C.padLoss G s (publicKey p r) (secret p r))

variable {R : Type} [Fintype R] [Nonempty R]

def pId (init : Public p → R → A) : ℚ :=
  avg (fun r : Enrollment.Seed p => avg (fun u =>
    C.realSuccess G s (publicKey p r) (secret p r) (init (publicKey p r) u)))

def pWord (init : Public p → R → A) : ℚ :=
  avg (fun r : Enrollment.Seed p => avg (fun u =>
    C.wordSuccess G s (publicKey p r) (init (publicKey p r) u)))

/-- Equation (22.12), averaged over every key seed and an independent
initialization tape. No computational hypothesis is needed for this bound. -/
theorem active_bound (init : Public p → R → A) :
    C.pId G s init ≤ C.pWord G s init + activeError p s (C.epsilon G s) := by
  let E := activeError p s (C.epsilon G s)
  have key (r : Enrollment.Seed p) :
      avg (fun u => C.realSuccess G s (publicKey p r) (secret p r) (init (publicKey p r) u)) ≤
      avg (fun u => C.wordSuccess G s (publicKey p r) (init (publicKey p r) u)) + E := by
    have h (u : R) :
        C.realSuccess G s (publicKey p r) (secret p r) (init (publicKey p r) u) ≤
        C.wordSuccess G s (publicKey p r) (init (publicKey p r) u) + E := by
      have h₁ := C.per_key G s (publicKey p r) (key_statement p r).1
        (secret p r) (encode_zero (key_statement p r)) (init (publicKey p r) u)
      exact h₁.trans (add_le_add le_rfl (activeError_mono p s
        (peak_ge (fun q => C.padLoss G s (publicKey p q) (secret p q)) r)))
    have hh := avg_le h
    rwa [avg_add,avg_const] at hh
  have hh := avg_le key
  rw [avg_add,avg_const] at hh
  exact hh

theorem epsilon_attained :
    C.epsilon G s = 0 ∨ ∃ (r : Enrollment.Seed p) (a : Plan.Slot A (s*p.rounds) p.rounds),
      let P := publicKey p r
      let T := (C.train P).slotTest P G (secret p r) (C.finalTest G P)
        0 p.rounds (s*p.rounds) a
      test T ∧ advantage G T = C.epsilon G s := by
  rcases peak_attained (fun q => C.padLoss G s (publicKey p q) (secret p q)) with h|⟨r,hr⟩
  · exact .inl h
  let P := publicKey p r
  rcases (C.train P).epsilon_cases P G (secret p r) (C.finalTest G P)
      0 p.rounds (s*p.rounds) with h|⟨a,ha⟩
  · exact .inl (hr.symm.trans h)
  · exact .inr ⟨r,a,(C.train P).slot_test P G _ _ ((C.finalStage P).session_test P G _)
      0 ⟨le_rfl,zero_le_one⟩ _ _ a,ha.trans hr⟩

end Adversary
end
end SSEID.Protocol
