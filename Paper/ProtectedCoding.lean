import Paper.ProtectedRepeat

/-! # Binary choices on disjoint p-step loops -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Protected
open Williams Williams.Components Signed Periods Streams
open Matrix Function Finset
open Classical
variable {m n p d b k a i j r s w L u t : ℕ}
variable {A : Mat m m} {x y z : Seq m}
open Williams.Restriction.Windows (Same Repeats)

structure Coding (A : Mat m m) (p b d : ℕ) where
  feed : Bits b → Seq m
  legal : ∀ z, OK A (feed z)
  closed : ∀ z, IsPeriodicPt shift d (feed z)
  read : ∀ x y, Same (b*p) (feed x) (feed y) → x=y
  localize : ∀ x y, ∀ a k, Outside a k x y →
    ∀ i < d, i < a*p ∨ (a+k)*p ≤ i → feed x i = feed y i

def width (p k : ℕ) := (k+3)*p

/-- Any interval of the stated width contains k complete binary slots.
The uncontrolled final loop may use up to two more slots. -/
theorem position (hp : 0 < p) (e : d ≤ b*p+2*p) (f : L+width p k ≤ d) :
    ∃ a, a+k ≤ b ∧ L ≤ a*p ∧ (a+k)*p ≤ L+width p k := by
  let a := L/p+1
  have x : L < a*p := by
    rw [mul_comm]; exact Nat.lt_mul_div_succ _ hp
  have y : a*p ≤ L+p := by
    rw [show a=L/p+1 from rfl,Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self L p) _
  have z : (a+k)*p+2*p ≤ L+width p k := by
    rw [add_mul,width,add_mul k];omega
  exact ⟨a,Nat.le_of_mul_le_mul_right (by omega : (a+k)*p ≤ b*p) hp,x.le,by omega⟩

variable {C : Coding A p b d} {x₁ y₁ : Bits b}

theorem beyond (h : Outside a k x₁ y₁) (l : L ≤ a*p) (r : (a+k)*p ≤ L+w)
    (i : ℕ) (hi : i < d) (q : i < L ∨ L+w ≤ i) : C.feed x₁ i = C.feed y₁ i :=
  C.localize _ _ a k h i hi (by omega)

abbrev Cases (d : ℕ) (F : Finset (Seq m)) :=
  (Fin d × Fin d) ⊕ (Fin d × {z // z ∈ F})

def Bad (C : Coding A p b d) (k : ℕ) (F : Finset (Seq m)) (c : Cases d F)
    (x : Bits b) : Prop :=
  match c with
  | .inl (t,u) => 0 < u.val ∧ u.val + width p k ≤ d ∧
      Echo d t.val u.val (2*width p k) (C.feed x)
  | .inr (t,z) => Same (2*width p k) (shift^[t.val] (C.feed x)) z.val

end WilliamsSSE.Paper.Protected
end
