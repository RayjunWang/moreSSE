import Paper.FactorParameters

/-! # Size estimates for elementary matrices in two coordinates -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Factorial
open Williams WilliamsSSE.Bridge Polynomial
open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Symbols
variable {N n j m k : ℕ} {u v z : Z} {R : Type} [CommRing R]
variable (a : SG.Vector N)
open Williams.Congruence Matrix

abbrev M2 := Matrix (Fin 2) (Fin 2) Z
def Good (n b : ℕ) (A : M2) := ∀ i j, (A i j).natDegree ≤ n ∧ Small b (A i j)

namespace Good
variable {d b c : ℕ} {A B : M2} {i j : Fin 2}

theorem mul (u : Good n b A) (v : Good d c B) : Good (n+d) (b+c+1) (A*B) := by
  intro i j
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  constructor
  · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (Nat.add_le_add (u i 0).1 (v 0 j).1)
    · exact natDegree_mul_le.trans (Nat.add_le_add (u i 1).1 (v 1 j).1)
  exact ((u i 0).2.mul (v 0 j).2).add ((u i 1).2.mul (v 1 j).2)

theorem lower (u : Good n b A) (d : n ≤ m) (t : b ≤ k) : Good m k A :=
  fun i j => ⟨(u i j).1.trans d,(u i j).2.bigger t⟩

theorem step (ij : i ≠ j) (d : z.natDegree ≤ n) (h : Small b z) :
    Good n b (1 + Matrix.single i j z) := by
  intro s t
  by_cases a : i = s ∧ j = t
  · obtain ⟨rfl,rfl⟩ := a
    simpa [one_apply,ij] using And.intro d h
  by_cases y : s = t
  · subst s
    simpa [Matrix.single_apply,one_apply,a] using
      And.intro (show (1:Z).natDegree ≤ n by simp) (Small.one b)
  simpa [Matrix.single_apply,one_apply,a,y] using
    And.intro (show (0:Z).natDegree ≤ n by simp) (Small.zero b)

end Good

def east (z : Z) : M2 := 1 + Matrix.single 0 1 z
def south (z : Z) : M2 := 1 + Matrix.single 1 0 z

theorem east_ok {b : ℕ} (d : z.natDegree ≤ n) (h : Small b z) :
    Good n b (east z) := Good.step (by decide : (0:Fin 2) ≠ 1) d h

theorem south_ok {b : ℕ} (d : z.natDegree ≤ n) (h : Small b z) :
    Good n b (south z) := Good.step (by decide : (1:Fin 2) ≠ 0) d h

theorem step_lift {i j : Fin 2} (ne : i ≠ j) (z : Z) (k : ℕ) :
    Saturation.Lift Rotation.ids (root i j (reduce k z)) (1 + Matrix.single i j z) := by
  have d : Depth.Word 1 (1 + Matrix.single i j z) := by
    simpa using Depth.Word.step (s:=(1:Z)) i j ne z
  exact ⟨Congruence.determinant d,Elementary.of_word d,_,Displays.elementary Rotation.ids ne z,
    by rw [push_root];rfl⟩

theorem east_lift (z : Z) (k : ℕ) :
    Saturation.Lift Rotation.ids (root 0 1 (reduce k z)) (east z) :=
  step_lift (i:=0) (j:=1) (by decide) z k

theorem south_lift (z : Z) (k : ℕ) :
    Saturation.Lift Rotation.ids (root 1 0 (reduce k z)) (south z) :=
  step_lift (i:=1) (j:=0) (by decide) z k

end WilliamsSSE.Paper.Factorial
end
