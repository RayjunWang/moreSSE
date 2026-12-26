import Paper.ComparisonPool

/-! # Logarithmically many factors in the commutative case -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Comparison
open Matrix Williams Williams.PositiveDelay WilliamsSSE.Linear
open Williams.Components hiding Allowed Recurrent Phases
open WilliamsSSE.Signed (Chain)
open Prescription (Admissible)
variable {G H : Type} [Group G] [Group H] {k : ℕ} {σ : G →* H}
  {l : List G} {T : Set G} {x : G} {y : H}

theorem selection [Finite H] (σ : G →* H) (T : Set G) (b : Nat.card H ≤ 2^k) :
    ∃ l : List G, (∀ x ∈ l, x ∈ T) ∧ l.length ≤ k ∧ Submonoid.closure (σ '' T) ≤ pool σ l := by
  by_contra! fail
  have h (j : ℕ) (t : j≤k+1) :
      ∃ l : List G, (∀ x ∈ l, x ∈ T) ∧ l.length=j ∧ 2^j ≤ Nat.card (pool σ l) := by
    induction j with
    | zero => exact ⟨[],by simp,rfl,by rw [pow_zero];exact Nat.card_pos⟩
    | succ j ih =>
      obtain ⟨l,m,g,d⟩ := ih (by omega)
      have u : ¬ σ '' T ⊆ pool σ l := fun s =>
        fail l m (by omega) (Submonoid.closure_le.mpr s)
      obtain ⟨_,⟨x,r,rfl⟩,a⟩ := Set.not_subset.mp u
      exact ⟨x::l, List.forall_mem_cons.mpr ⟨r,m⟩,by simp [g],
        by rw [pow_succ'];exact (Nat.mul_le_mul_left 2 d).trans (twice a)⟩
  obtain ⟨l,_,_,e⟩ := h (k+1) le_rfl
  have q := Nat.card_le_card_of_injective (fun x : pool σ l => (x:H)) Subtype.val_injective
  exact (Nat.pow_lt_pow_right (by decide : 1<2) (Nat.lt_succ_self k)).not_ge
    (e.trans (q.trans b))

theorem collect (c : ∀ x y : H, Commute x y)
    (p : y ∈ pool σ (x::l)) :
    ∃ k : ℕ, ∃ v ∈ pool σ l, y=σ x^k*v := by
  induction p using Submonoid.closure_induction with
  | one => exact ⟨0,1,one_mem _,by simp⟩
  | mem y m =>
    obtain ⟨u,h,rfl⟩ := m
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨1,1,one_mem _,by simp⟩
    · exact ⟨0,_,accept _ h,by simp⟩
  | mul a b _ _ i j =>
    obtain ⟨m,A,h,rfl⟩ := i
    obtain ⟨n,B,r,rfl⟩ := j
    exact ⟨m+n,_,mul_mem h r,by rw [pow_add,← mul_assoc,← mul_assoc,
      mul_assoc (σ x^m), (c A _).eq];simp only [mul_assoc]⟩

end WilliamsSSE.Paper.Comparison
end
