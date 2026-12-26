import Paper.ParallelEarly

/-! # Matched marker returns, Perron values and the complete orbit requirements -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Parallel
open Williams Williams.Components WilliamsSSE.Marker Matrix
open Signed Periods Streams Growth Finset
variable {m p d j n : ℕ} {A B : Mat m m} {C : Mat n n}
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {U : Matrix I I ℕ} {V : Matrix J J ℕ} {R : Matrix I J ℕ} {t : Pin I} {q : Pin J}

def retains (m : ℕ) (U : Matrix I I ℕ) (q : Pin J) : Prop :=
  (∀ d : ℕ, ∀ [NeZero d], d ≤ m → orbits q.core d = orbits U d) ∧
  (∀ d : ℕ, ∀ [NeZero d], m < d → min 2 (orbits U d) ≤ orbits q.core d)

omit [DecidableEq I] in
theorem retain {P : Matrix I (Option J) ℕ} (w : Action.Word U q.graph P)
    (c : Ample n q) (r : m ≤ n) : retains m U q := by
  have e (d : ℕ) [NeZero d] (h : d ≤ n) : orbits q.core d = orbits U d := by
    rw [← early c d h]
    have z := move_points w d
    rw [size,size] at z
    exact Nat.eq_of_mul_eq_mul_right (NeZero.pos _) z.symm
  refine ⟨fun d _ h => e d (h.trans r),?_⟩
  intro d _ _
  rcases le_total d n with h|h
  · exact (min_le_right _ _).trans_eq (e d h).symm
  exact (min_le_left _ _).trans (later c d h)

def rate (U : Matrix I I ℕ) (r : ℝ) := ∃ x, Perron.Eigen U r x

theorem matched [Nonempty I] [Nonempty J] {S : Matrix J I ℕ}
    (w : Lag U V R S n) (a : Marker.Full U) (b : Marker.Full V) (m : ℕ) :
    ∃ (L H : Type) (_ : Fintype L) (_ : Fintype H) (_ : DecidableEq L) (_ : DecidableEq H)
      (t : Pin L) (q : Pin H) (P : Matrix I (Option L) ℕ) (Q : Matrix J (Option H) ℕ)
      (r s : ℝ),
      Action.Word U t.graph P ∧ Action.Word V q.graph Q ∧
      Marker.Full t.core ∧ Marker.Full q.core ∧
      (∀ j, t.first j = q.first j) ∧ Perron.returns t = Perron.returns q ∧
      1 < s ∧ s < r ∧ rate t.graph r ∧ rate q.graph r ∧
      rate t.core s ∧ rate q.core s ∧ retains m U t ∧ retains m V q := by
  obtain ⟨L,H,i,j,e,g,t,q,P,Q,k,l,y,z,c,d,v⟩ := Marker.paired w a b m
  obtain ⟨h,s,R,x,u,f⟩ := Perron.common c.1 c.2.1 d.1 d.2.1 v
  have t₁ : s*h < 1 :=
    (mul_lt_mul_of_pos_left x.beyond (zero_lt_one.trans x.growth)).trans x.room
  have t₂ : s < h⁻¹ := by rw [← one_div]; exact (lt_div_iff₀ x.start).mpr t₁
  exact ⟨L,H,i,j,e,g,t,q,P,Q,h⁻¹,s,l,y,c.2.1,d.2.1,Pin.same v,f,x.growth,t₂,
    x.ambient,u.ambient,x.core,u.core,retain l c z,retain y d z⟩

end WilliamsSSE.Paper.Parallel
end
