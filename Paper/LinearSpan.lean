import Paper.ConeChoice

/-! # Semilinear sets and their images -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.LinearSets
open Finset
variable {I J K : Type} {M N : Type} [AddCommMonoid M] [AddCommMonoid N]


/-- Nonnegative integral combinations of the finite list of directions. -/
inductive Span (s : Finset M) : M → Prop
  | zero : Span s 0
  | gen {x} : x ∈ s → Span s x
  | add {x y} : Span s x → Span s y → Span s (x+y)

variable {s : Finset M} {x y : M}

theorem Span.scale (h : Span s x) (k : ℕ) : Span s (k • x) := by
  induction k with
  | zero => rw [zero_smul]; exact .zero
  | succ k ih => rw [succ_nsmul]; exact ih.add h

theorem Span.sum (t : Finset I) (g : I → M) (h : ∀ i ∈ t, Span s (g i)) :
    Span s (∑ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [sum_empty];exact .zero
  | @insert i t a ih =>
    rw [sum_insert a]
    exact (h i (mem_insert_self ..)).add (ih fun j p => h j (mem_insert_of_mem p))

theorem Span.linear [DecidableEq M] :
    Span s x ↔ ∃ a : s → ℕ, ∑ i : s, (a i) • i.val = x := by
  constructor
  · intro h
    induction h with
    | zero => exact ⟨0,by simp⟩
    | @gen y p =>
      refine ⟨fun i => if i = (⟨y,p⟩ : s) then 1 else 0,?_⟩
      simp [ite_smul]
    | add _ _ ih ik =>
      obtain ⟨a,rfl⟩ := ih
      obtain ⟨b,rfl⟩ := ik
      exact ⟨a+b,by simp [add_smul,sum_add_distrib]⟩
  · rintro ⟨a,rfl⟩
    exact .sum _ _ fun i _ => (Span.gen i.property).scale _

theorem Span.image [DecidableEq N] (g : M →+ N) (h : Span s x) :
    Span (s.image g) (g x) := by
  induction h with
  | zero => rw [map_zero];exact .zero
  | gen p => exact .gen (mem_image_of_mem g p)
  | add _ _ ih ik => rw [map_add];exact ih.add ik

theorem Span.lift [DecidableEq N] (g : M →+ N) {z : N} (h : Span (s.image g) z) :
    ∃ y, Span s y ∧ g y = z := by
  induction h with
  | zero => exact ⟨0,.zero,map_zero _⟩
  | gen p =>
    obtain ⟨y,q,rfl⟩ := mem_image.mp p
    exact ⟨y,.gen q,rfl⟩
  | add _ _ ih ik =>
    obtain ⟨u,p,rfl⟩ := ih
    obtain ⟨v,q,rfl⟩ := ik
    exact ⟨u+v,p.add q,map_add _ _ _⟩

abbrev Family (M : Type) := M × Finset M
abbrev ListOf (M : Type) := Finset (Family M)

def Member (t : ListOf M) (x : M) :=
  ∃ b ∈ t, ∃ y, Span b.2 y ∧ b.1 + y = x

def points [DecidableEq M] (s : Finset M) : ListOf M := s.image (fun x => (x,∅))

theorem Span.empty (h : Span ∅ x) : x = 0 := by
  induction h with
  | zero => rfl
  | gen p => exact (notMem_empty _ p).elim
  | add _ _ ih ik => rw [ih,ik,zero_add]

theorem point_mem [DecidableEq M] : Member (points s) x ↔ x ∈ s := by
  constructor
  · rintro ⟨b,h,y,p,rfl⟩
    obtain ⟨z,a,rfl⟩ := mem_image.mp h
    simpa only [Span.empty p,add_zero] using a
  · intro h
    exact ⟨(x,∅),mem_image_of_mem _ h,0,.zero,add_zero x⟩

theorem member_union [DecidableEq M] (t : Finset I) (g : I → ListOf M) :
    Member (t.biUnion g) x ↔ ∃ i ∈ t, Member (g i) x := by
  constructor
  · rintro ⟨b,p,h⟩
    obtain ⟨i,z,u⟩ := mem_biUnion.mp p
    exact ⟨i,z,b,u,h⟩
  · rintro ⟨i,z,b,u,h⟩
    exact ⟨b,mem_biUnion.mpr ⟨i,z,u⟩,h⟩

end WilliamsSSE.Paper.LinearSets
