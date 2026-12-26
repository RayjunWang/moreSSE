import Paper.ProtectedNew

/-! # A finite shift-invariant set of phases, with distinguishable prefixes -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Protected
open Williams Williams.Components Signed Periods Streams
open Matrix Function Finset
open Classical
variable {m n p d b k a i j r s w L u t : ℕ}
variable {A : Mat m m} {x y z : Seq m}
open Williams.Restriction.Windows (Same Repeats)
variable {F G : Finset (Seq m)} {N K e : ℕ}

theorem valid_shift (h : OK A x) (i : ℕ) : OK A (shift^[i] x) := by
  intro j
  rw [Streams.iterate,Streams.iterate,show j+1+i=j+i+1 by omega]
  exact h _

theorem per_shift (h : 0 < period x) (i : ℕ) : period (shift^[i] x) = period x :=
  minimalPeriod_apply_iterate (minimalPeriod_pos_iff_mem_periodicPts.mp h) _

def phases (x : Seq m) (d : ℕ) := (univ : Finset (Fin d)).image fun i => shift^[i.val] x

theorem phase_iff : y ∈ phases x d ↔ ∃ i : Fin d, shift^[i.val] x = y := by
  simp [phases]

theorem shift_phase (g : period x = d) (h : y ∈ phases x d) : shift y ∈ phases x d := by
  obtain ⟨i,rfl⟩ := phase_iff.mp h
  apply phase_iff.mpr
  rw [show shift (shift^[i.val] x) = shift^[i.val+1] x from
    (iterate_succ_apply' _ _ _).symm]
  by_cases e : i.val+1 < d
  · exact ⟨⟨i.val+1,e⟩,rfl⟩
  have q : i.val+1 = period x := by omega
  rw [q]
  exact ⟨⟨0,by omega⟩,(show shift^[period x] x = x from isPeriodicPt_minimalPeriod _ _).symm⟩

def seed (A : Mat m m) (e : ℕ) := (range (e+1)).biUnion (exacts A)

theorem seed_iff : x ∈ seed A e ↔ OK A x ∧ 0 < period x ∧ period x ≤ e := by
  rw [seed,mem_biUnion]
  constructor
  · rintro ⟨i,t,g⟩
    have b := mem_range.mp t
    cases i with
    | zero => simp [exacts] at g
    | succ i =>
      obtain ⟨u,v⟩ := (mem_exacts _).mp g
      exact ⟨u,by omega,by omega⟩
  rintro ⟨u,v,y⟩
  let _ : NeZero (period x) := ⟨v.ne'⟩
  exact ⟨period x,mem_range.mpr (by omega),(mem_exacts _).mpr ⟨u,rfl⟩⟩

def UniqueAt (F : Finset (Seq m)) (d : ℕ) :=
  ∃ x, period x = d ∧ ∀ y, y ∈ F ∧ period y = d ↔ y ∈ phases x d

structure Family (A : Mat m m) (e w n : ℕ) (F : Finset (Seq m)) : Prop where
  members : ∀ x ∈ F, OK A x ∧ 0 < period x ∧ period x ≤ n
  closed : ∀ x ∈ F, shift x ∈ F
  covers : seed A e ⊆ F
  one : ∀ d, e < d → d ≤ n → UniqueAt F d
  distinct : ∀ x ∈ F, ∀ y ∈ F, Same w x y → x=y
  small : F.card ≤ (seed A e).card + n*n

end WilliamsSSE.Paper.Protected
end
