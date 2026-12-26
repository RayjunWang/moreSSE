import Paper.RegisterAdjugate
import Paper.Diagonal

/-! # Search and bounded prime tests -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset MinorWeights
variable {d m p e : X → ℕ} {z : X → ℤ}

theorem Can.first {S : X → ℕ → Bool}
    (p : Can Γ a) (h : Inspect Γ a fun x i => S x i = true)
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

theorem Read.dvd (v : Read Γ a) (w : Read Γ b) : Test Γ (fun x => a x ∣ b x) :=
  ((w.mod v).eq (.lit 0)).congr fun _ => Nat.dvd_iff_mod_eq_zero.symm

theorem Can.prime (v : Can Γ p) : Test Γ (fun x => (p x).Prime) := by
  refine (((Can.lit 2).le v).and (v.all_lt (S:=fun x i => i ∣ p x → i=1) ?_)).congr
    fun _ => Nat.prime_def_lt.symm
  intro Y Δ w i k _
  exact (k.dvd (v.pull w)).imp (k.eq (.lit 1))

theorem Read.primeFactor (v : Read Γ m) (w : Can Γ p) :
    Test Γ (fun x => p x ∈ (m x).primeFactors) :=
  (w.prime.and ((w.read.dvd v).and (v.eq (.lit 0)).not)).congr
    fun _ => Nat.mem_primeFactors.symm

theorem Can.cut (v : Can Γ a) (e : ∀ x, f x ≤ a x)
    (h : Inspect Γ (fun x => a x+1) (fun x i => i ≤ f x)) : Can Γ f := by
  have t := v.add (.lit 1)
  have z := t.sum (u:=fun x i => bit (i ≤ f x)) fun w _ q p => (h w q p).can
  apply (z.sub (.lit 1)).congr
  intro x
  have r : (∑ i ∈ range (a x+1), bit (i ≤ f x)) = f x+1 := by
    rw [← sum_subset (range_mono (Nat.add_le_add_right (e x) 1)) (fun i _ d =>
      bit_no (show ¬ i≤f x from by simpa [mem_range] using d))]
    exact (sum_congr rfl (fun i d => bit_yes (Nat.le_of_lt_succ (mem_range.mp d)))).trans
      (by simp)
  rw [r,Nat.add_sub_cancel]

end WilliamsSSE.Paper.Machine
end
