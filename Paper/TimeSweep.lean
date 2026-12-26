import Paper.TimePopulation

/-! # Projection to missing periods and the binary sign columns -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
open WilliamsSSE.Signed (Mat)
open Machine (toggleEntry toggles)
open WilliamsSSE.Periods Finset
namespace Sweep
variable {N m k : ℕ} {E : Mat m m} {x y u : SG.Vector N} {i : Fin N}

abbrev Field (N : ℕ) := Fin (N+1) → SG.Vector N

def span (C : Field N) := AddSubgroup.closure (Set.range fun j : Fin N => C j.castSucc)
def feasible (C : Field N) := C (Fin.last N) ∈ span C
def binary (C : Field N) := ∀ i : Fin N, C i.castSucc + C i.castSucc = 0

theorem generator (C : Field N) (i : Fin N) : C i.castSucc ∈ span C :=
  AddSubgroup.subset_closure ⟨i,rfl⟩

def mask (E : Mat m m) (N : ℕ) : SG.Vector N →+ SG.Vector N where
  toFun x i := if count (i.val+1) E=0 then x i else 0
  map_zero' := by ext;simp
  map_add' x y := by funext i;dsimp only [Pi.add_apply];split <;> simp

theorem difference (E : Mat m m) (x : SG.Vector N) : x-mask E N x ∈ SG.group E N := by
  rw [← SG.resolve (x-mask E N x)]
  apply AddSubgroup.sum_mem
  intro i _
  by_cases e : count (i.val+1) E=0
  · simp [mask,e]
  exact SG.phase_mem _ i (Nat.pos_of_ne_zero e) _

def seed (E : Mat m m) (x : SG.Vector N) (i : Fin (N+1)) :=
  mask E N (if h : i.val < N then toggleEntry E ⟨i.val,h⟩ else x)

theorem seed_col (E : Mat m m) (x : SG.Vector N) (i : Fin N) :
    seed E x i.castSucc = mask E N (toggleEntry E i) := by simp [seed]

theorem seed_goal (E : Mat m m) (x : SG.Vector N) :
    seed E x (Fin.last N) = mask E N x := by simp [seed]

theorem seed_binary (E : Mat m m) (x : SG.Vector N) : binary (seed E x) := by
  intro i
  rw [seed_col,← map_add]
  unfold toggleEntry
  split
  · rw [SG.twice,map_zero]
  · simp

theorem seed_le (E : Mat m m) (x : SG.Vector N) : span (seed E x) ≤ SG.group E N := by
  apply (AddSubgroup.closure_le _).mpr
  rintro z ⟨i,rfl⟩
  change seed E x i.castSucc ∈ SG.group E N
  rw [seed_col]
  have q : toggleEntry E i ∈ SG.group E N := by
    rw [← Machine.toggles_one]
    exact Machine.toggles_mem _ _
  have p := (SG.group E N).sub_mem q (difference E (toggleEntry E i))
  rwa [sub_sub_cancel] at p

theorem seed_test (E : Mat m m) (x : SG.Vector N) :
    x ∈ SG.group E N ↔ feasible (seed E x) := by
  rw [feasible,seed_goal]
  constructor
  · intro e
    obtain ⟨t,h⟩ := Machine.sign_certificate e
    have r : mask E N x = mask E N (toggles E t) := by
      funext i
      simp only [mask,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
      split
      next b => exact h _ b
      next _ => rfl
    rw [r,toggles,map_sum]
    apply AddSubgroup.sum_mem
    intro i _
    split
    · simp
    · rw [← seed_col E x];exact generator _ _
  intro h
  have t := (SG.group E N).add_mem (difference E x) (seed_le E x h)
  rwa [sub_add_cancel] at t

end Sweep

end WilliamsSSE.Paper.Fast
end
