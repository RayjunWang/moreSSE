import Paper.ShortNumber

/-!
# The middle factor on the new target set
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ShortEdges
open Williams Williams.Components WilliamsSSE.Bridge WilliamsSSE.Signed WilliamsSSE.Paper
open Matrix Polynomial Periods Decoration
open scoped Fin.CommRing Fin.NatCast
variable {m n l d : ℕ} {A : Mat m m} {B : Mat n n} {g : Fin m → Fin n}
variable {t : ℕ} {C : Mat l l} {r : Fin l → ℕ}
variable (a : Cover A C r t) (v : Layer a.loc r t n)

namespace Cover

def middle : Mat m n := Matrix.of fun i j =>
  if h : r (v.p j) ≠ t+1 then A i (v.old j h) else C (a.loc i) (v.p j)

def ticket (i : Fin m) (j : Fin n) (u : ℕ) :=
  if h : r (v.p j) ≠ t+1 then a.key i (v.old j h) u else u

theorem present (i : Fin m) (j : Fin n) (h : r (v.p j) ≠ t+1) :
    a.middle v i j = A i (v.old j h) ∧ ∀ u, a.ticket v i j u = a.key i (v.old j h) u :=
  ⟨dif_pos h,fun _ => dif_pos h⟩

theorem new_column (i : Fin m) (j : Fin n) (h : r (v.p j) = t+1) :
    a.middle v i j = C (a.loc i) (v.p j) ∧ ∀ u, a.ticket v i j u = u :=
  ⟨dif_neg (not_not.mpr h),fun _ => dif_neg (not_not.mpr h)⟩

theorem at_old (o : Ordered C r) (i j : Fin m) :
    a.middle v i (v.g j) = A i j ∧ ∀ u, u < A i j → a.ticket v i (v.g j) u = a.key i j u := by
  by_cases h : r (v.p (v.g j)) ≠ t+1
  · have e := a.present v i (v.g j) h
    rw [v.recover] at e
    exact ⟨e.1,fun u _ => e.2 u⟩
  push Not at h
  obtain ⟨e,y⟩ := a.new_column v i (v.g j) h
  rw [e,v.through]
  by_cases m : r (a.loc i) ≤ t
  · exact ⟨(a.eq i j m).symm,fun u _ => (y u).trans (a.unchanged i j u m).symm⟩
  rw [v.through] at h
  have n := a.zero o i _ (lt_of_not_ge m) h
  have z : A i j = 0 := by
    by_contra! k
    have q : a.key i j 0 < C (a.loc i) (a.loc j) :=
      a.numbered.land i j 0 trivial (Nat.pos_of_ne_zero k)
    omega
  rw [n,z]
  simp

end Cover

end WilliamsSSE.Paper.ShortEdges
end
