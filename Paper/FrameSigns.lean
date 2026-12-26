import Paper.Streaming
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! # Short representatives for sign vectors of partial products -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Frames
open Growth
variable {G S : Type} [Group G] [AddCommGroup S]
  {σ : G → S} {l r : List G} {x y : G} {a b : S} {k : ℕ}

structure Signs (σ : G → S) : Prop where
  mul : ∀ x y, σ (x*y) = σ x + σ y
  double : ∀ a : S, a+a=0

theorem Signs.one (s : Signs σ) : σ 1 = 0 := by
  simpa using (s.mul 1 1).trans (s.double _)

theorem Signs.inv (s : Signs σ) (x : G) : σ x⁻¹ = σ x := by
  apply add_left_cancel (a:=σ x)
  rw [← s.mul,mul_inv_cancel,s.one,s.double]

def values (σ : G → S) (l : List G) := generated (l.map σ)

theorem front (s : Signs σ) (u : a ∈ values σ (x::l)) :
    a ∈ values σ l ∨ ∃ b ∈ values σ l, a = σ x + b := by
  let H := values σ l
  let K : AddSubgroup S := {
    carrier := {a | a ∈ H ∨ ∃ b ∈ H, a = σ x + b}
    zero_mem' := .inl H.zero_mem
    add_mem' := by
      rintro a b (i | ⟨c,t,rfl⟩) (j | ⟨d,v,rfl⟩)
      · exact .inl (H.add_mem i j)
      · exact .inr ⟨_,H.add_mem i v,add_left_comm ..⟩
      · exact .inr ⟨_,H.add_mem t j,add_assoc ..⟩
      · exact .inl (by rw [add_add_add_comm,s.double,zero_add]; exact H.add_mem t v)
    neg_mem' := by
      intro a h
      have e : -a = a := neg_eq_of_add_eq_zero_left (s.double a)
      rwa [e] }
  have v : values σ (x::l) ≤ K := by
    rw [values,List.map_cons,gen_cons]
    exact ⟨.inr ⟨0,H.zero_mem,(add_zero _).symm⟩,fun _ h => .inl h⟩
  exact v u

theorem pack (s : Signs σ) [Finite S] (l : List G) :
    ∃ k : ℕ, 2^k ≤ Nat.card (values σ l) ∧ ∀ a ∈ values σ l,
      ∃ r : List G, List.Sublist r l ∧ r.length ≤ k ∧ σ r.prod = a := by
  induction l with
  | nil =>
    refine ⟨0,Nat.card_pos,fun a h => ⟨[],.slnil,le_rfl,?_⟩⟩
    have z : values σ [] ≤ ⊥ := gen_le.mpr (by simp)
    exact s.one.trans (show a = 0 from z h).symm
  | cons x l ih =>
    obtain ⟨k,u,v⟩ := ih
    have w : values σ l ≤ values σ (x::l) := grows (σ x) (l.map σ)
    by_cases t : values σ l = values σ (x::l)
    · rw [← t]
      refine ⟨k,u,fun a h => ?_⟩
      obtain ⟨r,p,q,f⟩ := v a h
      exact ⟨r,p.cons x,q,f⟩
    · refine ⟨k+1,?_,fun a h => ?_⟩
      · rw [pow_succ']
        exact (Nat.mul_le_mul_left _ u).trans (twice w t)
      rcases front s h with z | ⟨b,m,rfl⟩
      · obtain ⟨r,p,q,f⟩ := v a z
        exact ⟨r,p.cons x,q.trans (Nat.le_succ k),f⟩
      · obtain ⟨r,p,q,f⟩ := v b m
        exact ⟨x::r,p.cons_cons x,Nat.succ_le_succ q,by rw [List.prod_cons,s.mul,f]⟩

theorem small_repr (s : Signs σ) [Finite S] (w : Nat.card S ≤ 2^k) (h : a ∈ values σ l) :
    ∃ r : List G, List.Sublist r l ∧ r.length ≤ k ∧ σ r.prod = a := by
  obtain ⟨m,u,v⟩ := pack s l
  obtain ⟨r,p,q,f⟩ := v a h
  have le : 2^m ≤ 2^k := u.trans ((upper _).trans w)
  exact ⟨r,p,q.trans ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp le),f⟩

end WilliamsSSE.Paper.Frames
