import Paper.FactorThree

/-! # Raising congruence precision by elementary shears -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Factorial
open Williams WilliamsSSE.Bridge Polynomial
open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Symbols
variable {N n j m k : ℕ} {u v z : Z} {R : Type} [CommRing R]
variable (a : SG.Vector N)
open Williams.Congruence Matrix
variable {I : Type} [Fintype I] [DecidableEq I] {A B : Matrix I I Z}
  {s : Finset (I × I)} {i j : I}

theorem square_matrix (u : (reduce k).mapMatrix A = 0) (v : (reduce k).mapMatrix B = 0) :
    (reduce (k+k)).mapMatrix (A*B) = 0 := by
  ext i j
  change reduce (k+k) ((A*B) i j) = 0
  rw [Matrix.mul_apply,map_sum]
  exact Finset.sum_eq_zero fun t _ => square_zero
    (congrFun (congrFun u i) t : reduce k (A i t) = 0)
    (congrFun (congrFun v t) j : reduce k (B t j) = 0)

theorem changed (u : (reduce k).mapMatrix A = 0) (v : (reduce k).mapMatrix B = 1) :
    (reduce (k+k)).mapMatrix ((1+A)*B) =
      (reduce (k+k)).mapMatrix B + (reduce (k+k)).mapMatrix A := by
  have t := square_matrix u (B:=B-1) (by rw [map_sub,v,map_one,sub_self])
  rw [Matrix.mul_sub,Matrix.mul_one,map_sub,sub_eq_zero] at t
  rw [Matrix.add_mul,Matrix.one_mul,map_add,t]

def Clean (k : ℕ) (s : Finset (I × I)) (A : Matrix I I Z) :=
  (reduce k).mapMatrix A = 1 ∧ ∀ i j, (i,j) ∈ s ∨ i=j →
    reduce (k+k) (A i j) = (1 : Matrix I I (RingAt (k+k))) i j

theorem Clean.step (h : Clean k s A) (i j : I) :
    ∃ B, Depth.Word ((X:Z)^k) B ∧ Clean k (insert (i,j) s) (B*A) := by
  by_cases t : i = j
  · refine ⟨1,.empty,?_⟩
    rw [Matrix.one_mul]
    refine ⟨h.1,fun r l b => h.2 r l ?_⟩
    simp only [Finset.mem_insert,Prod.mk.injEq] at b
    grind
  have u : reduce k (-A i j) = 0 := by
    have y : reduce k (A i j) = (1:Matrix I I (RingAt k)) i j :=
      congrFun (congrFun h.1 i) j
    rw [map_neg,y,one_apply,if_neg t,neg_zero]
  let D := Matrix.single i j (-A i j)
  have d : (reduce k).mapMatrix D = 0 := by
    change Matrix.map _ _ = _
    rw [Matrix.map_single,u,Matrix.single_zero]
  refine ⟨1+D,?_,?_,?_⟩
  · obtain ⟨x,r⟩ := Phase.divisible u
    dsimp [D]
    rw [r]
    exact Depth.Word.step _ _ t _
  · rw [map_mul,map_add,map_one,d,add_zero,h.1,mul_one]
  intro r l e
  have z := congrFun (congrFun (changed d h.1) r) l
  change reduce (k+k) (((1+D)*A) r l) =
    reduce (k+k) (A r l) + reduce (k+k) (D r l) at z
  rw [z]
  by_cases p : i = r ∧ j = l
  · obtain ⟨rfl,rfl⟩ := p
    simp [D,t]
  have y : (r,l) ∈ s ∨ r=l := by
    simp only [Finset.mem_insert,Prod.mk.injEq] at e
    grind
  rw [h.2 r l y]
  simp [D,p]

theorem Clean.clear (h : Clean k ∅ A) (s : Finset (I × I)) :
    ∃ B, Depth.Word ((X:Z)^k) B ∧ Clean k s (B*A) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,.empty,by rw [Matrix.one_mul];exact h⟩
  | @insert p s _ ih =>
    obtain ⟨B,t,u⟩ := ih
    obtain ⟨C,v,y⟩ := u.step p.1 p.2
    exact ⟨C*B,v.join t,by rw [Matrix.mul_assoc];exact y⟩

theorem Clean.correct (h : Clean k ∅ A) :
    ∃ B, Depth.Word ((X:Z)^k) B ∧ (reduce (k+k)).mapMatrix (B*A) = 1 := by
  obtain ⟨B,t,u⟩ := h.clear Finset.univ
  exact ⟨B,t,Matrix.ext fun i j => u.2 i j (.inl (Finset.mem_univ _))⟩

theorem clean : Clean (N+1) ∅ (triple a) := by
  refine ⟨triple_low a,?_⟩
  intro i j h
  simp only [Finset.notMem_empty,false_or] at h
  subst j
  rw [triple_high,one_apply_eq]

end WilliamsSSE.Paper.Factorial
end
