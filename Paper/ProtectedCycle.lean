import Paper.ProtectedConcat

/-! # Closing a chosen concatenation and locating any letter in it -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Protected
open Williams Williams.Components Signed Periods Streams
open Matrix Function Finset
open Classical
variable {m n p d b k a i j r s w L u t : ℕ}
variable {A : Mat m m} {x y z : Seq m}
open Williams.Restriction.Windows (Same Repeats)

theorem close {i : Fin m} (hd : 0 < d) (g : Segment A d i i x) :
    ∃ y, OK A y ∧ IsPeriodicPt shift d y ∧ Same d y x := by
  let y : Seq m := fun n => x (n%d)
  have h : ∀ k, k ≤ d → (y k).1 = (x k).1 := by
    intro k e
    rcases e.eq_or_lt with rfl|e
    · simp [y,g.src,g.dst]
    simp [y,Nat.mod_eq_of_lt e]
  refine ⟨y,?_,?_,fun j e => congrArg x (Nat.mod_eq_of_lt e)⟩
  · intro n
    have t := Nat.mod_lt n hd
    have f : y n = x (n%d) := rfl
    have e : y (n+1) = y (n%d+1) := congrArg x (Nat.mod_add_mod n d 1).symm
    rw [f,e,h _ t]
    exact g.ok _ t
  change shift^[d] y = y
  funext n
  rw [Streams.iterate]
  simp [y]

theorem cut_lt (i : Fin b) (h : j<p) : i.val*p+j < b*p := by
  have g := Nat.mul_le_mul_right p i.isLt
  rw [Nat.succ_mul] at g
  omega

theorem split_loc (hp : 0 < p) (h : i<b*p) :
    ∃ u : Fin b, ∃ j < p, i=u.val*p+j := by
  have f : i/p < b := (Nat.div_lt_iff_lt_mul hp).mpr h
  refine ⟨⟨i/p,f⟩,i%p,Nat.mod_lt _ hp,?_⟩
  change i = i/p*p+i%p
  rw [mul_comm,Nat.div_add_mod]

theorem locate (hp : 0 < p) (h : i<b*p) (e : i < a*p ∨ (a+k)*p ≤ i) :
    ∃ u : Fin b, ∃ j < p, i=u.val*p+j ∧ (u.val < a ∨ a+k ≤ u.val) := by
  obtain ⟨u,j,l,rfl⟩ := split_loc hp h
  refine ⟨u,j,l,rfl,?_⟩
  rcases e with e|e
  · left; by_contra! x
    have := Nat.mul_le_mul_right p x
    omega
  right
  by_contra! x
  have f := Nat.mul_le_mul_right p x
  rw [Nat.succ_mul] at f
  omega

end WilliamsSSE.Paper.Protected
end
