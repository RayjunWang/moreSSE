import Paper.CornerDeviation

/-! # Images of the elements already accounted for in a radical layer -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f g x y z t : E} {n m k j h : ℕ} {π : E →+* F}
variable {O : Object Λ z e} {u v : Loop O} {I : Ideal E}
  {P : Subgroup (Loop O)}

def represented (P : Subgroup (Loop O)) (I : Ideal E) (p : 1 ≤ n) : AddSubgroup E where
  carrier := {x | x ∈ I^n ∧ ∃ u ∈ P, dev u - x ∈ I^(n+1)}
  zero_mem' := ⟨(I^n).zero_mem,1,P.one_mem,by simp [dev_one]⟩
  add_mem' := by
    rintro x y ⟨a,u,h,g⟩ ⟨b,v,k,l⟩
    have c : dev u ∈ I^n := by simpa using (I^n).add_mem (lower g) a
    have d : dev v ∈ I^n := by simpa using (I^n).add_mem (lower l) b
    refine ⟨(I^n).add_mem a b,u*v,P.mul_mem h k,?_⟩
    rw [dev_mul,show dev u+dev v+dev v*dev u-(x+y)=
      (dev u-x)+(dev v-y)+dev v*dev u by abel]
    exact (I^(n+1)).add_mem ((I^(n+1)).add_mem g l) (deeper p d c)
  neg_mem' := by
    rintro x ⟨a,u,h,g⟩
    have c : dev u ∈ I^n := by simpa using (I^n).add_mem (lower g) a
    have d := deeper p c (dev_inv c)
    refine ⟨(I^n).neg_mem a,u⁻¹,P.inv_mem h,?_⟩
    have k : dev u⁻¹ - -x = dev (u⁻¹*u) - dev u*dev u⁻¹ - (dev u-x) := by
      rw [dev_mul];abel
    rw [k,inv_mul_cancel,dev_one,zero_sub]
    exact (I^(n+1)).sub_mem ((I^(n+1)).neg_mem d) g

theorem represented_self (p : 1 ≤ n) (a : dev u ∈ I^n) (t : u ∈ P) :
    dev u ∈ represented P I p := ⟨a,u,t,by simp⟩

theorem represented_deeper (p : 1 ≤ n) (a : x ∈ I^(n+1)) :
    x ∈ represented P I p :=
  ⟨lower a,1,P.one_mem,by rw [dev_one,zero_sub];exact (I^(n+1)).neg_mem a⟩

theorem represented_multiple (p : 1 ≤ n) (a : dev u ∈ I^n) (t : u^k ∈ P) :
    k • dev u ∈ represented P I p :=
  ⟨(I^n).nsmul_mem a k,u^k,t,(dev_pow p a k).2⟩

theorem layer_next (p : 1 ≤ n) (t : dev u ∈ represented P I p)
    (a : ∀ w : Loop O, dev w ∈ I^(n+1) → w ∈ P) : u ∈ P := by
  obtain ⟨_,v,h,b⟩ := t
  have q : u*v⁻¹ ∈ P := a _ (by
    rw [dev_diff]
    apply Ideal.mul_mem_left
    simpa only [neg_sub] using (I^(n+1)).neg_mem b)
  simpa using P.mul_mem q h

end WilliamsSSE.Paper.Corner
end
