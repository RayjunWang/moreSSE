import Paper.TimeMatrix

/-! # Search on a short interval -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}

open Finset
variable {u : X → ℕ → ℕ} {S : X → ℕ → Prop}

theorem Brief.describe (p : Brief Γ a) (q : ∀ x, f x < a x)
    (h : Inspect Γ a S) (e : ∀ x i, i < a x → (S x i ↔ f x=i)) : Can Γ f := by
  refine (p.sum (u:=fun x i => i*bit (S x i)) ?_).congr ?_
  · exact fun v _ k t => k.mul (h v k t).can
  · intro x
    rw [sum_eq_single_of_mem (f x) (mem_range.mpr (q x))]
    · rw [bit_yes ((e x _ (q x)).mpr rfl),mul_one]
    · intro i hi t
      rw [bit_no (mt (e x _ (mem_range.mp hi)).mp (Ne.symm t)),mul_zero]

theorem Brief.least (p : Brief Γ a) (h : Inspect Γ a S) (q : ∀ x, f x < a x)
    (e : ∀ x, S x (f x)) (t : ∀ x i, S x i → f x ≤ i) : Can Γ f := by
  apply p.describe (S:=fun x i => S x i ∧ ∀ j < i, ¬ S x j) q
  · intro Y Δ v i k l
    refine (h v k l).and ((show Brief Δ i from ⟨k,(p.short.pull v).mono fun y => (l y).le⟩).all_lt ?_)
    intro Z Θ w j r b
    exact (h (v.comp w) r fun z => (b z).trans (l _)).not
  · intro x i _
    constructor
    · rintro ⟨g,w⟩
      exact le_antisymm (t _ _ g) (le_of_not_gt fun z => w _ z (e x))
    · rintro rfl
      exact ⟨e x,fun j l g => (t _ _ g).not_gt l⟩

theorem Brief.supplied (e : ∀ x, f x ≤ a x) (p : Brief Γ a)
    (h : ∀ {Y : Type} {Δ : View Y} (v : Query Δ Γ) {i : Y → ℕ},
      Can Δ i → (∀ y, i y ≤ a (v y)) → Test Δ (fun y => f (v y) = i y)) : Can Γ f :=
  (p.add (.lit 1)).describe (S:=fun x i => f x=i)
    (fun x => Nat.lt_succ_of_le (e x))
    (fun v _ k t => h v k fun y => Nat.le_of_lt_succ (t y)) fun _ _ _ => Iff.rfl


theorem Brief.first {S : X → ℕ → Bool}
    (p : Brief Γ a) (h : Inspect Γ a fun x i => S x i = true)
    (z : ∀ x, ∃ i < a x, S x i = true) :
    Can Γ fun x => ((List.range (a x)).find? (S x)).getD 0 := by
  let f (x) := ((List.range (a x)).find? (S x)).getD 0
  have k (x) : S x (f x) ∧ f x < a x ∧ ∀ j, j < f x → !S x j := by
    obtain ⟨i,d,c⟩ := z x
    have l : (List.range (a x)).find? (S x) ≠ none :=
      fun e => by have := List.find?_range_eq_none.mp e i d; simp [c] at this
    obtain ⟨j,r⟩ := Option.ne_none_iff_exists'.mp l
    have t := List.find?_range_eq_some.mp r
    have h : f x = j := by unfold f; rw [r];rfl
    rw [h]
    exact ⟨t.1,List.mem_range.mp t.2.1,t.2.2⟩
  refine p.least (f:=f) (S:=fun x i => S x i) (fun v _ y b => h v y b)
    (fun x => (k x).2.1) (fun x => (k x).1) ?_
  intro x i e
  by_contra! s
  have := (k x).2.2 _ s
  simp [e] at this

theorem Can.dvd (v : Can Γ a) (w : Can Γ b) : Test Γ (fun x => a x ∣ b x) :=
  (w.mod v).zero.congr fun _ => Nat.dvd_iff_mod_eq_zero.symm


theorem Brief.cut (v : Brief Γ a) (e : ∀ x, f x ≤ a x)
    (h : Inspect Γ (fun x => a x+1) (fun x i => i ≤ f x)) : Can Γ f := by
  have t := v.add (.lit 1)
  have z := t.sum (u:=fun x i => bit (i ≤ f x)) fun w _ q p => (h w q p).can
  apply (z.sub (.lit 1)).congr
  intro x
  have r : (∑ i ∈ range (a x+1), bit (i ≤ f x)) = f x+1 := by
    rw [← sum_subset (range_mono (Nat.add_le_add_right (e x) 1)) (fun i _ d =>
      bit_no (show ¬ i≤f x from fun e => d (mem_range.mpr (Nat.lt_succ_of_le e))))]
    exact (sum_congr rfl (fun i d => bit_yes (Nat.le_of_lt_succ (mem_range.mp d)))).trans
      (by simp)
  rw [r,Nat.add_sub_cancel]

end WilliamsSSE.Paper.Fast
end
