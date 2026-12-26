import Paper.LowThird

/-! # Converting the period-three formula to signed data modulo nine -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LowPeriods
open Williams.PositiveDelay WilliamsSSE.Signed WilliamsSSE.Orders WilliamsSSE.Periods
open WilliamsSSE.Patterns WilliamsSSE.Orbits Matrix Finset
open scoped Fin.CommRing Fin.NatCast Classical
variable {m n d : ℕ} {P : Mat m n} {Q : Mat n m}
open Second
variable {A B C : Type}
open Williams.StationaryTriangles
variable {R R' : Rect m n} {S S' : Rect n m}
open WilliamsSSE.LocalTest

theorem cube_nine {x y : ℤ} (h : (x : ZMod 9) = (y : ZMod 9)) :
    (cubeDiv x : Fin 3) = (cubeDiv y : Fin 3) := by
  have e : ((x^3-x : ℤ) : ZMod 9) = ((y^3-y : ℤ) : ZMod 9) := by
    simp only [Int.cast_sub,Int.cast_pow,h]
  rw [ZMod.intCast_eq_intCast_iff'] at e
  change (cubeDiv x : ZMod 3) = (cubeDiv y : ZMod 3)
  rw [ZMod.intCast_eq_intCast_iff',cubeDiv,cubeDiv]
  norm_num at e ⊢
  omega

theorem choose_three {x y : ℤ} (h : (x : Fin 3) = (y : Fin 3)) :
    (chooseTwo x : Fin 3) = (chooseTwo y : Fin 3) := by
  have t : ∀ a b : Fin 3, 2*a=2*b → a=b := by decide
  apply t
  rw [← show ((2:ℤ):Fin 3) = 2 by decide,← Int.cast_mul,← Int.cast_mul,twice_choose,twice_choose]
  simp only [Int.cast_mul,Int.cast_sub,Int.cast_one,h]

theorem three_residue (a : modM 8 R = modM 8 R') (b : modM 8 S = modM 8 S') :
    (threeSum R S : Fin 3) = (threeSum R' S' : Fin 3) := by
  have r := small_cast (SG.mod_down (q:=2) (by decide) _ _ a)
  have s := small_cast (SG.mod_down (q:=2) (by decide) _ _ b)
  have e (i k) : (mass R S i k : Fin 3) = (mass R' S' i k : Fin 3) := by
    simp only [mass,face,Int.cast_mul,r,s]
  have u (i k) := choose_three (e i k)
  have v (i k) := choose_three (x:=mass R S i k+1) (y:=mass R' S' i k+1)
    (by rw [Int.cast_add,Int.cast_add,e])
  have w (i k) := cube_nine (small_entry a i k)
  simp only [threeSum,firstPart,restPart,rowPart,colPart,fixedTerm,colTail,rowTail,above,
    fromHere,Int.cast_add,Int.cast_sum,Int.cast_mul,Int.cast_sub,Int.cast_pow,u,v,w,s,e]
  simp only [mass,face,Int.cast_mul,r,s]

theorem signed_three {N : ℕ} (h : 3 ≤ N) (R : Rect m n) (S : Rect n m) :
    atLevel 2 (SG.project h ((SG.rule N).cost R S)) = (threeSum R S : Fin 3) := by
  refine signed (k:=2) (q:=8) h ?_ (fun P Q => (threeSum P Q : Fin 3)) three_natural
    (fun a b => three_residue a b) R S
  rw [Counting.modulus]
  decide

theorem third_nine (R : Rect m n) (S : Rect n m) :
    atLevel 2 ((SG.rule 3).cost R S) =
    atLevel 2 ((SG.rule 3).cost (ints (reduce 8 R)) (ints (reduce 8 S))) := by
  rw [← read_rule (k:=2) (N:=3) le_rfl,signed_three,three_natural]
  exact three_residue (mod_reduce _ _).symm (mod_reduce _ _).symm

end WilliamsSSE.Paper.LowPeriods
end
