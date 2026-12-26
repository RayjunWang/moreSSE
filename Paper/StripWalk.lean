import Paper.StripPower

/-! # Monotone paths suffice to detect reachability -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Strip
open WilliamsSSE.Paper.Words Matrix Finset
open WilliamsSSE.Signed (Mat)
open scoped Classical
variable {I J K L : Type} [Fintype I]
  {m n r k d a b : ℕ} {A : Mat m m} {B : Mat n n} {U : Mat m n} {V : Mat n m}

namespace Diagram
variable [DecidableEq I] (D : Diagram I A B k)

def seen (v : I) : Prop := ∃ i, 0 < D.go (D.level v) i v
def sent (v : I) : Prop := ∃ i, 0 < D.come (D.level v) v i

theorem seen_at (i : Fin m) : D.seen (D.left i) := by
  refine ⟨i,?_⟩
  rw [D.lo.here,D.go_zero]
  simp [inc]

theorem sent_iff (v : I) : D.sent v ↔ D.dual.seen v := by
  unfold seen sent
  rw [D.dual_go]
  rfl

theorem sent_at (i : Fin m) : D.sent (D.left i) :=
  (D.sent_iff _).mpr (D.dual.seen_at i)

theorem seen_of {v : I} {i : Fin m} (h : 0 < D.go d i v) : D.seen v :=
  ⟨i,by rwa [D.go_level h]⟩

theorem seen_up {v w : I} (p : D.seen v) (r : 0 < D.R v w) : D.seen w := by
  obtain ⟨i,h⟩ := p
  refine ⟨i,?_⟩
  rw [D.up r,D.go_succ]
  exact pos_mul.mpr ⟨v,h,r⟩

theorem seen_down {v w : I} (p : D.seen v) (r : 0 < D.S v w) : D.seen w := by
  obtain ⟨i,h⟩ := p
  have l := D.down r
  have q := D.bound v
  rw [l] at h
  have t : 0 < (D.go (D.level w+1)*D.S) i w := pos_mul.mpr ⟨v,h,r⟩
  rw [D.bounce (by omega)] at t
  obtain ⟨j,_,e⟩ := pos_mul.mp t
  exact ⟨j,e⟩

theorem seen_next {v w : I} (p : D.seen v) (r : 0 < (D.R+D.S) v w) : D.seen w := by
  rw [Matrix.add_apply] at r
  rcases (show 0 < D.R v w ∨ 0 < D.S v w by omega) with h|h
  · exact D.seen_up p h
  · exact D.seen_down p h

theorem sent_next {v w : I} (p : D.sent w) (r : 0 < (D.R+D.S) v w) : D.sent v := by
  rw [D.sent_iff] at p ⊢
  apply D.dual.seen_next p
  rw [Matrix.add_apply] at r
  change 0 < D.S v w + D.R v w
  rwa [add_comm]

theorem seen_all {v : I} (h : D.level v = 0) : D.seen v := by
  obtain ⟨i,rfl⟩ := D.lo.onto _ h
  exact D.seen_at i

theorem sent_all {v : I} (h : D.level v = 0) : D.sent v := by
  obtain ⟨i,rfl⟩ := D.lo.onto _ h
  exact D.sent_at i

end Diagram

end WilliamsSSE.Paper.Strip
end
