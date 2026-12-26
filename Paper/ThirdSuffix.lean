import Paper.ThirdLists

/-! # One descending pass computes all tail sums -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LowPeriods.Arithmetic
open Williams.PositiveDelay Williams.StationaryTriangles WilliamsSSE.Signed
open Matrix Finset
variable {X I : Type} {Γ Δ Φ U V : Set (X → ℤ)} {a b c m n d : ℕ}
  {f g : X → ℤ}

variable {F : Fin n → X → ℤ}

def suffix (F : Fin n → X → ℤ) (t : ℕ) (x : X) :=
  ∑ i, yes (t ≤ i.val) * F i x

def tails (F : Fin n → X → ℤ) (t : ℕ) :=
  {w : X → ℤ | ∃ j, t ≤ j ∧ j ≤ n ∧ w = suffix F j}

theorem suffix_end (F : Fin n → X → ℤ) : suffix F n = fun _ => 0 := by
  funext x
  apply sum_eq_zero
  intro i _
  simp [yes,not_le.mpr i.isLt]

theorem suffix_step (F : Fin n → X → ℤ) {t : ℕ} (r : t < n) :
    suffix F t = fun x => F ⟨t,r⟩ x + suffix F (t+1) x := by
  funext x
  have u : F ⟨t,r⟩ x = ∑ i : Fin n, if i = ⟨t,r⟩ then F i x else 0 := by simp
  unfold suffix
  rw [u,← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases a : t = i.val
  · have b : i = ⟨t,r⟩ := Fin.ext a.symm
    simp [b,yes]
  have b : i ≠ ⟨t,r⟩ := fun e => a (congrArg Fin.val e.symm)
  rw [if_neg b,zero_add,show (t ≤ i.val) = (t+1 ≤ i.val) from propext (by omega)]

theorem all_tails (h : Constants Γ) (p : ∀ i, Term Γ a (F i)) (t : ℕ) (r : t ≤ n) :
    Cost Γ ((n-t)*(a+1)) (tails F t) := by
  induction r using Nat.decreasingInduction with
  | self =>
    rw [Nat.sub_self,zero_mul]
    apply reuse
    rintro _ ⟨j,b,d,rfl⟩
    rw [le_antisymm d b,suffix_end]
    exact h 0
  | @of_succ t r ih =>
    have z : suffix F (t+1) ∈ tails F (t+1) := ⟨_,le_rfl,r,rfl⟩
    obtain ⟨k,Δ,d,u,w⟩ := ih.together (p ⟨t,r⟩)
    have j : F ⟨t,r⟩ ∈ Δ := w (Or.inr rfl)
    have l : suffix F (t+1) ∈ Δ := w (Or.inl z)
    refine ⟨_,_,?_,u.next j l .add,?_⟩
    · rw [show n-t = n-(t+1)+1 by omega,Nat.add_mul,one_mul]
      omega
    · rintro _ ⟨i,b,c,rfl⟩
      rcases b.eq_or_lt with rfl | y
      · rw [suffix_step F r]
        exact Set.mem_insert _ _
      exact Set.mem_insert_of_mem _ (w (Or.inl ⟨_,y,c,rfl⟩))

end WilliamsSSE.Paper.LowPeriods.Arithmetic
end
