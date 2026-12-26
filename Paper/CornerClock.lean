import Paper.CornerPath

/-! # Arithmetic of common clock exponents in the original order -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f g x y z t : E} {n m k j h : ℕ} {π : E →+* F}

def At (Λ : Subring E) (z : E) (k : ℕ) (x : E) := z^k*x ∈ Λ

theorem At.mono (p : z ∈ Λ) (a : At Λ z n x) (l : n ≤ m) : At Λ z m x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [At,add_comm,pow_add,mul_assoc]
  exact Λ.mul_mem (Λ.pow_mem p _) a

theorem At.add (a : At Λ z n x) (b : At Λ z n y) : At Λ z n (x+y) := by
  rw [At,mul_add]
  exact Λ.add_mem a b

theorem At.sub (a : At Λ z n x) (b : At Λ z n y) : At Λ z n (x-y) := by
  rw [At,mul_sub]
  exact Λ.sub_mem a b

theorem At.mul (a : At Λ z n x) (b : At Λ z m y) (c : ∀ x, Commute z x) :
    At Λ z (n+m) (x*y) := by
  rw [At,pow_add,mul_assoc,← mul_assoc (z^m),((c x).pow_left m).eq,mul_assoc x,← mul_assoc]
  exact Λ.mul_mem a b

theorem At.integral (p : x ∈ Λ) : At Λ z 0 x := by rwa [At,pow_zero,one_mul]

theorem Cleared.join (a : Cleared Λ z n x y) (b : Cleared Λ z m t e)
    (c : ∀ x, Commute z x) : Cleared Λ z (n+m) (x*t) (e*y) := by
  have k := At.mul (show At Λ z n x from a.1) (show At Λ z m t from b.1) c
  refine ⟨k,?_⟩
  rw [add_comm]
  exact At.mul (show At Λ z m e from b.2) (show At Λ z n y from a.2) c

structure Reduction (Λ : Subring E) (Ω : Subring F) (π : E →+* F) (z : E) (h : ℕ) : Prop where
  mem : z ∈ Λ
  central : ∀ x, Commute z x
  unit : ∃ v, v*z=1
  maps : ∀ x ∈ Λ, π x ∈ Ω
  onto : ∀ y ∈ Ω, ∃ x ∈ Λ, π x=y
  nil : ∀ x, π x=0 → x^h=0
  pos : 0 < h

end WilliamsSSE.Paper.Corner
end
