import Paper.LowKR
import Paper.PeriodMod

/-! # Reading an arbitrary positive coordinate on a smaller residue system -/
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

variable {k q N : ℕ}

theorem small_entry (h : modM q R = modM q R') (i : Fin m) (j : Fin n) :
    (R i j : ZMod (q+1)) = (R' i j : ZMod (q+1)) :=
  congrArg (fun x => x i j) h

theorem small_cast (h : modM q R = modM q R') (i : Fin m) (j : Fin n) :
    (R i j : Fin (q+1)) = (R' i j : Fin (q+1)) := small_entry h i j

theorem read_rule (h : k+1 ≤ N) (R : Rect m n) (S : Rect n m) :
    atLevel k (SG.project h ((SG.rule N).cost R S)) =
    atLevel k ((SG.rule (k+1)).cost R S) := by
  conv_rhs => rw [← SG.restrict_rule h]
  rfl

theorem signed (h : k+1 ≤ N) (b : q+1 ∣ Counting.index (k+1)+1)
    (v : Rect m n → Rect n m → Fin (k+1))
    (e : ∀ (P : Mat m n) (Q : Mat n m),
      atLevel k ((SG.rule (k+1)).cost (ints P) (ints Q)) = v (ints P) (ints Q))
    (z : ∀ {R R' : Rect m n} {S S' : Rect n m},
      modM q R = modM q R' → modM q S = modM q S' → v R S = v R' S')
    (R : Rect m n) (S : Rect n m) :
    atLevel k (SG.project h ((SG.rule N).cost R S)) = v R S := by
  rw [read_rule,Counting.nonnegative,e]
  exact z (SG.mod_down b _ _ (mod_reduce _ _)) (SG.mod_down b _ _ (mod_reduce _ _))

theorem choose_four {x y : ℤ} (h : (x : ZMod 4) = (y : ZMod 4)) :
    (chooseTwo x : Fin 2) = (chooseTwo y : Fin 2) := by
  have a : ((2*chooseTwo x : ℤ) : ZMod 4) = ((2*chooseTwo y : ℤ) : ZMod 4) := by
    rw [twice_choose,twice_choose]
    simp only [Int.cast_mul,Int.cast_sub,Int.cast_one,h]
  rw [ZMod.intCast_eq_intCast_iff'] at a
  change (chooseTwo x : ZMod 2) = (chooseTwo y : ZMod 2)
  rw [ZMod.intCast_eq_intCast_iff']
  norm_num at a ⊢
  omega

end WilliamsSSE.Paper.LowPeriods
end
