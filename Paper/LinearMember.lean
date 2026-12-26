import Paper.LinearForm

/-! # Membership in a finite union with a nonnegative degree -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.LinearSets
open Finset
variable {I J K : Type} {M N : Type} [AddCommMonoid M] [AddCommMonoid N]


variable [DecidableEq M] (mass : M →+ ℕ) (z : ∀ x, mass x = 0 → x = 0)
  {s : ListOf M} {x : M}

def InBox (b : Family M) (d : ℕ) (x : M) : Prop :=
  ∃ a : b.2 → Fin (d+1), b.1 + (∑ i : b.2, (a i).val • i.val) = x

instance box_dec (b : Family M) (d : ℕ) (x : M) : Decidable (InBox b d x) := by
  unfold InBox; infer_instance

omit [DecidableEq M] in
theorem box_small (b : Family M) (a : b.2 → ℕ)
    (p : b.1 + ∑ i : b.2, a i • i.val = x) (i : b.2) :
    a i ≤ mass x ∨ mass i.val = 0 := by
  by_cases h : mass i.val = 0
  · exact .inr h
  left
  rw [← p,map_add,map_sum]
  apply le_trans _ (Nat.le_add_left _ _)
  apply le_trans _ (single_le_sum (f:=fun i : b.2 => mass (a i • i.val))
    (fun _ _ => Nat.zero_le _) (mem_univ i))
  rw [map_nsmul,smul_eq_mul]
  exact Nat.le_mul_of_pos_right (a i) (Nat.pos_of_ne_zero h)

include z in
theorem boxed : Member s x ↔ ∃ b ∈ s, InBox b (mass x) x := by
  constructor
  · rintro ⟨b,p,y,h,e⟩
    obtain ⟨a,rfl⟩ := Span.linear.mp h
    refine ⟨b,p,fun i => ⟨min (a i) (mass x),Nat.lt_succ_of_le (min_le_right _ _)⟩,?_⟩
    apply Eq.trans _ e
    congr 1
    apply sum_congr rfl
    intro i _
    rcases box_small mass b a e i with q|q
    · simp [min_eq_left q]
    · simp [z _ q]
  · rintro ⟨b,p,a,e⟩
    exact ⟨b,p,_,Span.linear.mpr ⟨fun i => (a i).val,rfl⟩,e⟩

def decideMember (s : ListOf M) (x : M) : Decidable (Member s x) :=
  decidable_of_iff (∃ b ∈ s, InBox b (mass x) x) (boxed mass z).symm

omit [DecidableEq M] in
theorem inhabited (s : ListOf M) : (∃ x, Member s x) ↔ s.Nonempty := by
  constructor
  · rintro ⟨x,b,p,_⟩
    exact ⟨b,p⟩
  · rintro ⟨b,p⟩
    exact ⟨b.1,b,p,0,.zero,add_zero _⟩

end WilliamsSSE.Paper.LinearSets
