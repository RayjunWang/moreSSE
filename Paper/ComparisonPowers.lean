import Paper.ComparisonSelect

/-! # Reducing the exponents of a product of powers -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Comparison
open Matrix Williams Williams.PositiveDelay WilliamsSSE.Linear
open Williams.Components hiding Allowed Recurrent Phases
open WilliamsSSE.Signed (Chain)
open Prescription (Admissible)
variable {G H : Type} [Group G] [Group H] {k : ℕ} {σ : G →* H}
  {l : List G} {T : Set G} {x : G} {y : H}

def evaluate (l : List (G × ℕ)) := (l.map (fun u => u.1^u.2)).prod

theorem limited [Finite H] (a : H) (m : ℕ) :
    ∃ n < Nat.card H, a^n=a^m := by
  refine ⟨_,Nat.mod_lt m Nat.card_pos,?_⟩
  have e := congrArg (a^·) (Nat.mod_add_div m (Nat.card H))
  simpa only [pow_add,pow_mul,pow_card_eq_one',one_pow,mul_one] using e

theorem powers [Finite H] (c : ∀ x y : H, Commute x y)
    (p : y ∈ pool σ l) :
    ∃ v : List (G × ℕ), v.map Prod.fst=l ∧ (∀ a ∈ v, a.2<Nat.card H) ∧ σ (evaluate v)=y := by
  induction l generalizing y with
  | nil =>
    have e : pool σ []=⊥ := by
      apply le_bot_iff.mp
      rw [pool,Submonoid.closure_le]
      rintro _ ⟨_,h,_⟩
      contradiction
    rw [e,Submonoid.mem_bot] at p
    exact ⟨[],rfl,by simp,by simp [evaluate,p]⟩
  | cons x l ih =>
    obtain ⟨m,z,g,rfl⟩ := collect c p
    obtain ⟨v,r,b,w⟩ := ih g
    obtain ⟨n,h,u⟩ := limited (σ x) m
    refine ⟨(x,n)::v,by simp [r],List.forall_mem_cons.mpr ⟨h,b⟩,?_⟩
    change σ (x^n*evaluate v)=_
    rw [map_mul,map_pow,u,w]

theorem thin [Finite H] (c : ∀ x y : H, Commute x y)
    (b : Nat.card H ≤ 2^k) (p : y ∈ Submonoid.closure (σ '' T)) :
    ∃ v : List (G × ℕ), v.length≤k ∧ (∀ a ∈ v, a.1 ∈ T ∧ a.2<2^k) ∧
      σ (evaluate v)=y := by
  obtain ⟨l,m,g,t⟩ := selection σ T b
  obtain ⟨v,r,h,w⟩ := powers c (t p)
  refine ⟨v,by rw [← r,List.length_map] at g;exact g,?_,w⟩
  intro a e
  rw [← r] at m
  exact ⟨m _ (List.mem_map_of_mem e),(h _ e).trans_le b⟩

end WilliamsSSE.Paper.Comparison
end
