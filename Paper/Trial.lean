import Paper.Hybrid

/-!
# One malicious-verifier round

The state before a trial includes the fixed verifier tape. An abort is
compared with the zero label and its retained observation has no opening.
The guess is a raw element of Fin 4, including both encodings of index zero.
-/
set_option autoImplicit false
namespace SSEID.Protocol
open Codec Game Binding
noncomputable section
open scoped Classical

structure Node (p : Params) (A : Type) where
  D : VerifierString p
  ask : Message p → Option (Fin 4)
  next : Message p → Option (Fin 4 × Reply p) → A

namespace Node
variable {p : Params} {A : Type} (v : Node p A)
variable (P : Public p) (G : Generator p)

def label (m : Message p) : Fin 4 := (v.ask m).getD 0

def retain (f : Frame p) : A :=
  v.next f.1 ((v.ask f.1).map (fun e => (e,f.2)))

def realNext (x : Share p) (c : Coins p) : A :=
  let m := message p P G v.D (openings p x c)
  v.retain (honest p P G v.D x (position (v.label m)) c)

def real (x : Share p) (T : A → ℚ) : ℚ :=
  avg (fun c => T (v.realNext P G x c))

def trialPay (T : A → ℚ) (retry : ℚ) (g : Fin 4) (f : Frame p) : ℚ :=
  if g = v.label f.1 then T (v.retain f) else retry

def runTrial (T : A → ℚ) (retry : ℚ) : ℚ :=
  avg (fun g => avg (fun c =>
    v.trialPay T retry g (simulated p P G v.D (position g) c)))

def runRealTrial (x : Share p) (T : A → ℚ) (retry : ℚ) : ℚ :=
  avg (fun g => avg (fun c =>
    v.trialPay T retry g (honest p P G v.D x (position g) c)))

def simulate (T : A → ℚ) (fail : ℚ) : ℕ → ℚ
  | 0 => fail
  | j+1 => v.runTrial P G T (simulate T fail j)

theorem real_range (x : Share p) (T : A → ℚ) (hT : test T) :
    0 ≤ v.real P G x T ∧ v.real P G x T ≤ 1 :=
  avg_range (fun _ => hT _)

theorem trialPay_test (T : A → ℚ) (hT : test T) (u : ℚ) (hu : 0 ≤ u ∧ u ≤ 1)
    (g : Fin 4) : test (v.trialPay T u g) := by
  intro f
  unfold trialPay
  split
  · exact hT _
  · exact hu

theorem simulate_range (T : A → ℚ) (hT : test T) (fail : ℚ) (hf : 0 ≤ fail ∧ fail ≤ 1)
    (j : ℕ) : 0 ≤ v.simulate P G T fail j ∧ v.simulate P G T fail j ≤ 1 := by
  induction j with
  | zero => exact hf
  | succ j ih =>
    exact avg_range (fun g => avg_range (fun _ => v.trialPay_test T hT _ ih g _))

private theorem guess_value (a : Fin 4) (f : Fin 4 → ℚ) (u : ℚ) :
    avg (fun g => if g = a then f g else u) = (1/4) * f a + 3/4 * u := by
  have he : (fun g => if g = a then f g else u) =
      fun g => (if g = a then f g - u else 0) + u := by
    funext g
    split <;> ring
  rw [he,avg_value,Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos (Finset.mem_univ _),
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

theorem match_rate (x : Share p) (T : A → ℚ) (u : ℚ) :
    v.runRealTrial P G x T u = 1/4 * v.real P G x T + 3/4 * u := by
  unfold runRealTrial real
  rw [avg_swap]
  calc
    _ = avg (fun c => 1/4 * T (v.realNext P G x c) + 3/4 * u) := by
      apply avg_congr
      intro c
      let m := message p P G v.D (openings p x c)
      exact guess_value (v.label m)
        (fun g => T (v.retain (honest p P G v.D x (position g) c))) u
    _ = _ := by rw [avg_add, avg_mul, avg_const]

/-- The concrete tests for one guess and one switch of the hidden pad. -/
def padTest (x : Share p) (T : A → ℚ) (u : ℚ) (g : Fin 4) (r : Bool) : Pad p → ℚ :=
  hybridTest p P G v.D (position g) x (v.trialPay T u g) r

theorem padTest_test (x : Share p) (T : A → ℚ) (hT : test T)
    (u : ℚ) (hu : 0 ≤ u ∧ u ≤ 1) (g : Fin 4) (r : Bool) :
    test (v.padTest P G x T u g r) :=
  hybrid_test _ _ _ _ _ _ _ (v.trialPay_test T hT u hu g) _

theorem trial_gap (x : Share p) (hx : F p P x = 0) (T : A → ℚ) (u eps : ℚ)
    (he : ∀ g r, advantage G (v.padTest P G x T u g r) ≤ eps) :
    |v.runRealTrial P G x T u - v.runTrial P G T u| ≤ 2 * eps := by
  apply avg_gap
  intro g
  rw [two_mul]
  exact (frame_gap p P G v.D (position g) x hx (v.trialPay T u g)).trans
    (add_le_add (he g true) (he g false))

theorem cap_gap (x : Share p) (hx : F p P x = 0) (T : A → ℚ) (hT : test T)
    (fail : ℚ) (hf : 0 ≤ fail ∧ fail ≤ 1) (cap : ℕ) (eps : ℚ) (h0 : 0 ≤ eps)
    (he : ∀ j < cap, ∀ g r,
      advantage G (v.padTest P G x T (v.simulate P G T fail j) g r) ≤ eps) :
    |v.real P G x T - v.simulate P G T fail cap| ≤ (3/4:ℚ)^cap + 2*cap*eps := by
  induction cap with
  | zero =>
    have hu := v.real_range P G x T hT
    rw [simulate, pow_zero, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  | succ j ih =>
    have h := ih (fun a ha => he a (by omega))
    let u := v.simulate P G T fail j
    have h₁ : |v.real P G x T - v.runRealTrial P G x T u| ≤
        3/4 * ((3/4:ℚ)^j + 2*j*eps) := by
      rw [match_rate,show v.real P G x T - (1/4*v.real P G x T+3/4*u) =
          3/4*(v.real P G x T-u) by ring,abs_mul,abs_of_nonneg (by norm_num : (0:ℚ) ≤ 3/4)]
      exact mul_le_mul_of_nonneg_left h (by norm_num)
    rw [simulate]
    refine (gap_triangle h₁ (v.trial_gap P G x hx T u eps (he j (by omega)))).trans ?_
    rw [pow_succ,Nat.cast_succ]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℚ) j) h0]

end Node
end
end SSEID.Protocol
