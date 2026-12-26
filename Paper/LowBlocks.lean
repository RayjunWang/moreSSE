import Paper.LowTerms

/-! # Evaluating the four classes of period-three walks -/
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
variable {i j u : Fin m} {k l t : Fin n}

theorem free_count (P : Mat m n) (Q : Mat n m) (x : ¬Flat i j u) (y : ¬Flat k l t) :
    moveAt P Q i j u k l t = freeTerm (ints P) (ints Q) i j u k l t := by
  simp only [moveAt,both_vary x y,sum_num,size,freeTerm,face,entry]
  ring

theorem row_count (P : Mat m n) (Q : Mat n m) (x : ¬Flat i j u) (k : Fin n) :
    moveAt P Q i j u k k k = rowTerm (ints P) (ints Q) i j u k := by
  by_cases h : i=j ∧ i < u
  · obtain ⟨rfl,iu⟩ := h
    rw [repeated_target P Q k iu]
    simp [rowTerm,mass,face,yes,iu]
  have z : yes (i=j) * yes (i < u) = 0 := by rw [← yes_and,yes_not h]
  rw [rowTerm,← mul_assoc (yes (i=j)),z,zero_mul,add_zero]
  simp only [moveAt,other_target k x h,sum_num,size,mass,face,entry]
  ring

theorem col_count (P : Mat m n) (Q : Mat n m) (i : Fin m) (y : ¬Flat k l t) :
    moveAt P Q i i i k l t = colTerm (ints P) (ints Q) i k l t := by
  by_cases h : k=t ∧ k < l
  · obtain ⟨rfl,kl⟩ := h
    rw [repeated_source P Q i kl]
    simp [colTerm,mass,face,yes,kl]
  have z : yes (k=t)*yes (k < l) = 0 := by rw [← yes_and,yes_not h]
  rw [colTerm,← mul_assoc,z,zero_mul]
  simp only [moveAt,skip_source i y h,sum_const_zero]

theorem block_count (P : Mat m n) (Q : Mat n m) (i j u : Fin m) (k l t : Fin n) :
    (moveAt P Q i j u k l t : Fin 3) =
    (block (ints P) (ints Q) i j u k l t : Fin 3) := by
  by_cases x : Flat i j u
  · obtain ⟨rfl,rfl⟩ := x
    by_cases y : Flat k l t
    · obtain ⟨rfl,rfl⟩ := y
      rw [block_both,move_const_total]
      rfl
    rw [block_source _ _ i y,col_count _ _ i y]
  by_cases y : Flat k l t
  · obtain ⟨rfl,rfl⟩ := y
    rw [block_target _ _ x,row_count _ _ x]
  rw [block_neither _ _ x y,free_count _ _ x y]

end WilliamsSSE.Paper.LowPeriods
end
