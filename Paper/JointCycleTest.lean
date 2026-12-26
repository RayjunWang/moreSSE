import Paper.JointCycleLag

/-! # No loss of marked classes in cyclic suspension -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Joint
open Williams Williams.Components Williams.Action Matrix

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {g : I → ℕ} {h : J → ℕ} {d : K → ℕ} {n m l k : ℕ}
  {A P : Matrix I I ℕ} {B Q : Matrix J J ℕ} {C : Matrix K K ℕ}
  {H U : Matrix I J ℕ} {V Y : Matrix J I ℕ}
  {R : Matrix J K ℕ} {S : Matrix K J ℕ}
open Actions
variable {E F : Type}

variable {p : ℕ}


namespace Cycle

variable [NeZero p]

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [NeZero p] in
theorem aligned (p : ℕ) (U : Matrix I J ℕ) :
    Aligned (level p) (level p) (copies p U) := by
  intro x y a
  by_cases q : y.1=x.1
  · exact congrArg Fin.val q.symm
  simp [copies,q] at a

theorem reflect (p : ℕ) [NeZero p] {x y : Mark A}
    (h : Same (lift p x) (lift p y)) : Same x y := by
  change Realizes (spin p x.B) (spin p y.B) (copies p x.V * copies p y.U) at h
  rw [← copies_mul] at h
  have a := (phase_reduction (lift_lag (compose x.lag.flip y.lag))
    (live_spin x.live) (live_spin y.live) (follows x.B) (follows y.B)
    (aligned p _)).mp h
  have z := a.change (base p _) (base p _)
  rw [copies_equal] at z
  change Realizes ((returnAt (level p) (spin p x.B) p).submatrix _ _)
    ((returnAt (level p) (spin p y.B) p).submatrix _ _) _ at z
  rw [back,back] at z
  exact z

theorem count (p : ℕ) [NeZero p] (t : Count A n) : Count (spin p A) n := by
  obtain ⟨q⟩ := t
  have h : Nonempty (Classifier
      ((returnAt (level p) (spin p A) p).submatrix (base p I) (base p I)) (Fin n)) := by
    rw [back];exact ⟨q⟩
  obtain ⟨u⟩ := h
  let a := Classifier.move (base p I) u
  let pay := fun x => a.pay (atPhase (follows A) x)
  have test (x y) : Same x y ↔ pay x = pay y :=
    (phase_test (follows A) x y).trans (a.test _ _)
  choose f e using q.onto
  exact ⟨⟨pay,test,enough pay test (fun i => lift p (f i)) fun i j w =>
    (e i).symm.trans (((q.test _ _).mp (reflect p w)).trans (e j))⟩⟩

end Cycle

end WilliamsSSE.Paper.Joint
end
