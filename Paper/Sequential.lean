import Paper.Trial

/-!
# Sequential composition with a strict running-time cap

The state includes the verifier tape, session counter, transcript and any
auxiliary state. A silent slot is used after termination or for invalid
initial messages. Each live slot may use an arbitrary verifier string and
a different adaptive strategy. The loss is computed over the explicit
finite family of tests, not supplied as a security hypothesis.
-/
set_option autoImplicit false
namespace SSEID.Game
noncomputable section
open scoped Classical

variable {A : Type} [Fintype A]

def peak (f : A → ℚ) : ℚ :=
  (insert 0 (Finset.univ.image f)).max' (Finset.insert_nonempty _ _)

theorem peak_nonneg (f : A → ℚ) : 0 ≤ peak f :=
  Finset.le_max' _ _ (Finset.mem_insert_self _ _)

theorem peak_ge (f : A → ℚ) (a : A) : f a ≤ peak f :=
  Finset.le_max' _ _ (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem f (Finset.mem_univ a)))

theorem peak_attained (f : A → ℚ) : peak f = 0 ∨ ∃ a, f a = peak f := by
  have h : peak f ∈ insert 0 (Finset.univ.image f) :=
    Finset.max'_mem _ _
  rcases Finset.mem_insert.mp h with h|h
  · exact .inl h
  · obtain ⟨a,_,ha⟩ := Finset.mem_image.mp h
    exact .inr ⟨a,ha⟩
end
end SSEID.Game

namespace SSEID.Protocol
open Codec Game Binding
noncomputable section
open scoped Classical

structure Plan (p : Params) (A : Type) where
  step : A → A ⊕ Node p A

namespace Plan

variable {p : Params} {A : Type} (V : Plan p A) (P : Public p) (G : Generator p)

def real (x : Share p) (T : A → ℚ) : ℕ → A → ℚ
  | 0 => T
  | n+1 => fun a => match V.step a with
      | .inl a' => real x T n a'
      | .inr v => v.real P G x (real x T n)

def simulated (T : A → ℚ) (fail : ℚ) (cap : ℕ) : ℕ → A → ℚ
  | 0 => T
  | n+1 => fun a => match V.step a with
      | .inl a' => simulated T fail cap n a'
      | .inr v => v.simulate P G (simulated T fail cap n) fail cap

theorem sim_test (T : A → ℚ) (hT : test T) (fail : ℚ) (hf : 0 ≤ fail ∧ fail ≤ 1)
    (cap n : ℕ) : test (V.simulated P G T fail cap n) := by
  induction n with
  | zero => exact hT
  | succ n ih =>
    intro a
    simp only [simulated]
    cases V.step a with
    | inl b => exact ih b
    | inr v => exact v.simulate_range P G _ ih _ hf _

abbrev Slot (A : Type) (n cap : ℕ) := A × Fin n × Fin cap × Fin 4 × Bool

def slotTest (x : Share p) (T : A → ℚ) (fail : ℚ) (cap n : ℕ)
    (a : Slot A n cap) : Pad p → ℚ :=
  let K := V.simulated P G T fail cap a.2.1.val
  match V.step a.1 with
  | .inl _ => fun _ => 0
  | .inr v =>
    let u := v.simulate P G K fail a.2.2.1.val
    v.padTest P G x K u a.2.2.2.1 a.2.2.2.2

theorem slot_test (x : Share p) (T : A → ℚ) (hT : test T)
    (fail : ℚ) (hf : 0 ≤ fail ∧ fail ≤ 1) (cap n : ℕ) (a : Slot A n cap) :
    test (V.slotTest P G x T fail cap n a) := by
  have hk := V.sim_test P G T hT fail hf cap a.2.1.val
  unfold slotTest
  cases V.step a.1 with
  | inl _ => exact fun _ => ⟨le_rfl,zero_le_one⟩
  | inr v => exact v.padTest_test P G _ _ hk _ (v.simulate_range P G _ hk _ hf _) _ _

variable [Fintype A]

def epsilon (x : Share p) (T : A → ℚ) (fail : ℚ) (cap n : ℕ) : ℚ :=
  peak (fun a => advantage G (V.slotTest P G x T fail cap n a))

theorem epsilon_nonneg (x : Share p) (T : A → ℚ) (fail : ℚ) (cap n : ℕ) :
    0 ≤ V.epsilon P G x T fail cap n := peak_nonneg _

theorem epsilon_cases (x : Share p) (T : A → ℚ) (fail : ℚ) (cap n : ℕ) :
    V.epsilon P G x T fail cap n = 0 ∨ ∃ a,
      advantage G (V.slotTest P G x T fail cap n a) = V.epsilon P G x T fail cap n :=
  peak_attained _

theorem gap_at (x : Share p) (hx : F p P x = 0) (T : A → ℚ) (hT : test T)
    (fail : ℚ) (hf : 0 ≤ fail ∧ fail ≤ 1) (cap n i : ℕ) (hi : i ≤ n) (a : A) :
    |V.real P G x T i a - V.simulated P G T fail cap i a| ≤
      i * ((3/4:ℚ)^cap + 2*cap*V.epsilon P G x T fail cap n) := by
  let eps := V.epsilon P G x T fail cap n
  have hpos : 0 ≤ eps := V.epsilon_nonneg P G x T fail cap n
  let bound := (3/4:ℚ)^cap + 2*cap*eps
  have hb : 0 ≤ bound := by unfold bound; positivity
  induction i generalizing a with
  | zero =>
    rw [real, simulated, sub_self,abs_zero,Nat.cast_zero,zero_mul]
  | succ i ih =>
    have ih' : ∀ b, |V.real P G x T i b - V.simulated P G T fail cap i b| ≤
        (i : ℚ) * bound := ih (Nat.le_of_succ_le hi)
    simp only [real,simulated,Nat.cast_succ,add_mul,one_mul]
    cases hs : V.step a with
    | inl b => exact (ih' b).trans (le_add_of_nonneg_right hb)
    | inr v =>
      let K := V.simulated P G T fail cap i
      have h₁ : |v.real P G x (V.real P G x T i) - v.real P G x K| ≤
          (i:ℚ)*bound := avg_gap (fun _ => ih' _)
      have h₂ : |v.real P G x K - v.simulate P G K fail cap| ≤ bound := by
        apply v.cap_gap P G x hx K (V.sim_test P G T hT fail hf cap i) fail hf cap eps hpos
        intro j hj g r
        let slot : Slot A n cap := (a,⟨i,hi⟩,⟨j,hj⟩,g,r)
        have h := peak_ge (fun q => advantage G (V.slotTest P G x T fail cap n q)) slot
        change advantage G (V.slotTest P G x T fail cap n slot) ≤ eps at h
        have he : V.slotTest P G x T fail cap n slot =
            v.padTest P G x K (v.simulate P G K fail j) g r := by
          unfold slotTest
          simp only [slot, hs]
          rfl
        rw [he] at h
        exact h
      exact gap_triangle h₁ h₂

/-- The finite sequential simulation bound of equation (22.10). -/
theorem simulation_gap (x : Share p) (hx : F p P x = 0) (T : A → ℚ) (hT : test T)
    (fail : ℚ) (hf : 0 ≤ fail ∧ fail ≤ 1) (s : ℕ) (a : A) :
    let r := p.rounds
    |V.real P G x T (s*r) a - V.simulated P G T fail r (s*r) a| ≤
      s * (r:ℚ) * (3/4:ℚ)^r +
      2*s*(r:ℚ)^2*V.epsilon P G x T fail r (s*r) := by
  refine (V.gap_at P G x hx T hT fail hf p.rounds (s*p.rounds) _ le_rfl a).trans ?_
  apply le_of_eq
  rw [Nat.cast_mul]
  ring

end Plan
end
end SSEID.Protocol
