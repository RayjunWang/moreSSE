import Paper.LowReduce

/-! # The signed Kim–Roush formula and reduction modulo four -/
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

theorem kr_residue (a : modM 3 R = modM 3 R') (b : modM 3 S = modM 3 S') :
    (kr R S : Fin 2) = (kr R' S' : Fin 2) := by
  have r := small_cast (SG.mod_down (q:=1) (by decide) _ _ a)
  have s := small_cast (SG.mod_down (q:=1) (by decide) _ _ b)
  have c (i j) := choose_four (small_entry a i j)
  simp only [kr,krA,krB,krC,termA,termB,termC,Int.cast_add,Int.cast_sum,Int.cast_mul,
    Int.cast_pow,r,s,c]

theorem kim_roush {N : ℕ} (h : 2 ≤ N) (R : Rect m n) (S : Rect n m) :
    atLevel 1 (SG.project h ((SG.rule N).cost R S)) = (kr R S : Fin 2) := by
  refine signed (k:=1) (q:=3) h ?_ (fun P Q => (kr P Q : Fin 2)) kr_natural
    (fun a b => kr_residue a b) R S
  rw [Counting.modulus]
  decide

theorem second_four (R : Rect m n) (S : Rect n m) :
    atLevel 1 ((SG.rule 2).cost R S) =
    atLevel 1 ((SG.rule 2).cost (ints (reduce 3 R)) (ints (reduce 3 S))) := by
  rw [← read_rule (k:=1) (N:=2) le_rfl,kim_roush,kr_natural]
  exact kr_residue (mod_reduce _ _).symm (mod_reduce _ _).symm

end WilliamsSSE.Paper.LowPeriods
end
