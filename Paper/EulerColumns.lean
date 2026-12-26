import Paper.EulerUnique

/-! # The triangular solve for any signed coefficients -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Euler
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open Symbols (plus plus_mul)
open Residues Finset
variable {m n i j l : ℕ}
variable {x y z : A m}

variable {a b : Part y}

theorem as_sum (a : Part y) :
    a = ∑ i, coord y a i • basis y i := (represent a).symm

theorem apply_sum {G : Type} [AddCommGroup G] (p : Part y →+ G) (a : Part y) :
    p a = ∑ i, coord y a i • p (basis y i) := by
  conv_lhs => rw [as_sum a]
  simp only [map_sum,map_zsmul]

def entry (y : A m) (j i : Fin m) : ℤ :=
  coord 1 (Part.weigh y (basis y i)) j

theorem system (a : Part y) (j : Fin m) :
    coord 1 (Part.weigh y a) j = ∑ i, entry y j i * coord y a i := by
  rw [apply_sum (Part.weigh y) a,map_sum,Finset.sum_apply]
  apply sum_congr rfl
  intro i _
  rw [map_zsmul,Pi.smul_apply,zsmul_eq_mul,mul_comm]
  rfl

theorem column {z : A m} (e : y=T m^l*z) (i : Fin m) :
    Begins (l+i.val+1) (Part.weigh y (basis y i)) (ev m z) := by
  refine ⟨z,?_,rfl⟩
  rw [Part.weigh_val]
  change y*T m^(i.val+1)=_
  rw [e,add_assoc,pow_add (T m) l,mul_right_comm]

theorem below {z : A m} (e : y=T m^l*z) (j i : Fin m) (u : j.val < l+i.val) :
    entry y j i=0 :=
  coefficient j (zero_iff.mpr ((column e i).deep.mono (by omega)))

theorem diagonal_entry {z : A m} (e : y=T m^l*z) (j i : Fin m)
    (u : j.val=l+i.val) : entry y j i=ev m z :=
  coefficient j (by rw [u];exact column e i)

theorem system_unique {z : A m} (e : y=T m^l*z) (w : ev m z≠0)
    (c : Fin m → ℤ)
    (g : ∀ j : Fin m, l ≤ j.val →
      coord 1 (Part.weigh y a) j = ∑ i, entry y j i * c i)
    (k : Fin m) (u : l+k.val < m) : c k=coord y a k := by
  induction k using WellFoundedLT.induction with
  | ind k ih =>
    let j : Fin m := ⟨l+k.val,u⟩
    have d := g j (Nat.le_add_right _ _)
    rw [system a j] at d
    have f : (∑ i, (entry y j i * c i - entry y j i * coord y a i))=0 := by
      rw [sum_sub_distrib,← d,sub_self]
    rw [sum_eq_single k] at f
    · rw [diagonal_entry e j k rfl,← mul_sub] at f
      exact sub_eq_zero.mp ((mul_eq_zero.mp f).resolve_left w)
    · intro i _ ik
      rcases lt_or_gt_of_ne ik with h|h
      · rw [ih i h (by simp only [Fin.lt_def] at h;omega),sub_self]
      rw [below e j i (by simp only [j,Fin.lt_def] at *;omega),zero_mul,zero_mul,sub_self]
    · simp

end WilliamsSSE.Paper.Euler
end
