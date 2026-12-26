import Paper.DilationScale

/-! # A presentation pair for rotation of the coloured cycle -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Dilation
open Williams Williams.StationaryTriangles Matrix Patterns Signed Orders Periods
open scoped Fin.CommRing Fin.NatCast
variable {m n d N k j c : ℕ} [NeZero m] [NeZero d]
open Bridge Williams.PositiveDelay Polynomial
variable {M : Type} [AddCommGroup M] [Module Z M] {g : Fin m → M} {x : M}
  {f : Fin 2 → M}
open Williams.Restriction Williams.Restriction.Stable Williams.Congruence
open Williams.Congruence.Slots Williams.Congruence.Character
open Williams.Restriction.Truncation Williams.Layer
open WilliamsSSE.Rotation (ids F L D)

theorem act (p : Model (base c j) f) :
    Marks.cols f (L (y c) (y c^j)) = y c • f := by
  funext i
  fin_cases i <;> simp [Marks.cols,Marks.ev,Matrix.col,L,Fin.sum_univ_two,at_one p,returns p]

theorem based (c j : ℕ) : Elementary.aug.mapMatrix (base c j) = 1 := by
  ext i l
  fin_cases i <;> fin_cases l <;> simp [base,F,Elementary.aug,y]

def pair (p : Model (base c j) f) :
    Pair (base c j) (base c j) (y c • f) f where
  L := L (y c) (y c^j)
  D := D (y c) (y c^j)
  eqn := Rotation.relation _ _
  det := Rotation.detL _ _
  det' := Rotation.detD _ _
  act := act p
  left := Rotation.stableL _ _
  right := Elementary.both (Rotation.stableL _ _) (Rotation.detL _ _) (Rotation.detD _ _)
    (based c j) (based c j) (Rotation.relation _ _)

def z (c k : ℕ) := scale c k (tau k)

def invAt (c k j : ℕ) := scale c k (geometric (tau k * tau k ^ j) k)

abbrev normWord (c k j : ℕ) := normalizer (z c k) ((z c k)^j) (invAt c k j)

theorem reduced (c k : ℕ) : reduce k (y c) = z c k := by
  rw [z,tau,scale_reduce,subst_X]

theorem preserved (c k j : ℕ) :
    Preserves ids (normWord c k j) ((reduce k).mapMatrix (base c j)) := by
  have e : (reduce k).mapMatrix (base c j) = F (z c k) (z c k ^ j) := by
    ext i l
    fin_cases i <;> fin_cases l <;> simp [base,F,reduced]
  rw [e]
  apply Rotation.normal
  simpa [z,invAt] using congrArg (scale c k) (normal_inv k j)

def lift (p : Model (base c j) f) (k : ℕ) :
    Lifts ids k (base c j) (base c j) (y c • f) f where
  toPair := pair p
  u := leftWord (y c) ((y c)^j)
  v := rightWord (y c) ((y c)^j)
  left_lift := Rotation.left _ _
  right_lift := Rotation.right _ _
  W := normWord c k j
  src := preserved _ _ _
  dst := preserved _ _ _

theorem raw (c k : ℕ) (r : 0 < j) :
    comparison (reduce k) (normWord c k j) (normWord c k j)
      (leftWord (y c) ((y c)^j)) (rightWord (y c) ((y c)^j)) =
      push (scale c k) (rot k j) := by
  rw [rot,if_neg r.ne',push_compare,map_pow]
  simp [Character.comparison,compareWord,normWord,leftWord,rightWord,swap,push_root,
    reduced,z,invAt]

theorem read (p : Model (base c j) f) (h : 0 < k) (r : 0 < j) :
    (lift p k).relative h = push (scale c k) (rot k j) := by
  have t := rot_relative k j h
  change Character.omega (reduce k) (aug h) (normWord c k j) (normWord c k j)
    (leftWord (y c) ((y c)^j)) (rightWord (y c) ((y c)^j)) = _
  rw [Character.omega,raw c k r,strip,aug_map,t.2,map_one,inv_one,mul_one]

end WilliamsSSE.Paper.Dilation
end
