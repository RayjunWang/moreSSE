import Paper.Doubling

/-! # Retaining a short generating list in one pass -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Growth

variable {G : Type*} [AddGroup G] {s l : List G} {x : G} {H : AddSubgroup G}

def generated (s : List G) := AddSubgroup.closure {x | x ∈ s}

theorem gen_le : generated s ≤ H ↔ ∀ x ∈ s, x ∈ H := AddSubgroup.closure_le _

theorem included (h : x ∈ s) : x ∈ generated s := AddSubgroup.subset_closure h

theorem gen_cons : generated (x::s) ≤ H ↔ x ∈ H ∧ generated s ≤ H := by
  simp only [gen_le,List.forall_mem_cons]

theorem gen_append : generated (l++s) ≤ H ↔ generated l ≤ H ∧ generated s ≤ H := by
  simp only [gen_le,List.forall_mem_append]

theorem grows (x : G) (s : List G) : generated s ≤ generated (x::s) :=
  (gen_cons.mp le_rfl).2

variable (test : List G → G → Bool)

def update (s : List G) (x : G) : List G := if test s x then s else x::s

def keep (s l : List G) := l.foldl (update test) s

def Accurate := ∀ (s : List G) (x : G), test s x = true ↔ x ∈ generated s

theorem insert (h : Accurate test) (x : G) (s : List G) :
    generated (update test s x) = generated (x::s) := by
  unfold update
  split
  next e => exact le_antisymm (grows x s) (gen_cons.mpr ⟨(h s x).mp e,le_rfl⟩)
  next => rfl

theorem complete (h : Accurate test) (s l : List G) :
    generated (keep test s l) = generated (l++s) := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih =>
    change generated (keep test (update test s x) l) = _
    rw [ih,List.cons_append]
    apply le_antisymm
    · rw [gen_append,insert test h,gen_cons]
      have z := gen_cons.mp (show generated (x::(l++s)) ≤ generated (x::(l++s)) from le_rfl)
      exact ⟨(gen_append.mp z.2).1,z.1,(gen_append.mp z.2).2⟩
    · rw [gen_cons,gen_append]
      have z := gen_append.mp (show generated (l++update test s x) ≤ generated (l++update test s x)
        from le_rfl)
      rw [insert test h,gen_cons] at z
      exact ⟨z.2.1,z.1,z.2.2⟩

variable [Finite G]

theorem room (h : Accurate test) (s l : List G)
    (a : 2^s.length ≤ Nat.card (generated s)) :
    2^(keep test s l).length ≤ Nat.card (generated (keep test s l)) := by
  induction l generalizing s with
  | nil => exact a
  | cons x l ih =>
    apply ih (update test s x)
    unfold update
    split
    next => exact a
    next u =>
      have ne : generated s ≠ generated (x::s) := by
        intro e
        apply u
        rw [h s x,e]
        exact included List.mem_cons_self
      rw [List.length_cons,pow_succ']
      exact (Nat.mul_le_mul_left _ a).trans (twice (grows x s) ne)

theorem streaming (h : Accurate test) (l : List G) {k : ℕ} (g : Nat.card G ≤ 2^k) :
    generated (keep test [] l) = generated l ∧ (keep test [] l).length ≤ k := by
  refine ⟨by simpa using complete test h [] l,?_⟩
  have a := (room test h [] l Nat.card_pos).trans ((upper _).trans g)
  by_contra! b
  have z := (Nat.pow_le_pow_right (by decide : 0<2) (show k+1 ≤ _ from b)).trans a
  rw [pow_succ] at z
  have r : 0 < 2^k := pow_pos (by decide) _
  omega

end WilliamsSSE.Paper.Growth
