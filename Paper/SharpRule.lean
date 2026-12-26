import Paper.SharpLevel

/-! # Coordinatewise entry periods for arbitrary signed steps -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Sharp
open Williams.PositiveDelay WilliamsSSE.Signed WilliamsSSE.Orders WilliamsSSE.Periods
open WilliamsSSE.Patterns WilliamsSSE.Orbits Matrix Finset
open scoped Fin.CommRing Fin.NatCast Classical
variable {m n d : ℕ} {P : Mat m n} {Q : Mat n m}
open WilliamsSSE.LocalTest WilliamsSSE.Differences Williams.StationaryTriangles
open LowPeriods
variable {j L h k : ℕ}

variable {N : ℕ} {R R' : Rect m n} {S S' : Rect n m}

def Congruent (L : ℕ) (R R' : Rect m n) :=
  ∀ i t, R i t ≡ R' i t [ZMOD L]

theorem reduced_entry (a : L ∣ h+1) (R : Rect m n) (i t) :
    (reduce h R i t : ZMod L) = (R i t : ZMod L) := by
  have e := congrArg (ZMod.castHom a (ZMod L)) (small_entry (mod_reduce h R) i t)
  rw [map_intCast,map_intCast,entry,Int.cast_natCast] at e
  exact e

theorem reduced (e : Congruent L R R') (a : L ∣ h+1) (i t) :
    reduce h R i t ≡ reduce h R' i t [MOD L] := by
  rw [← ZMod.natCast_eq_natCast_iff,reduced_entry a,reduced_entry a,ZMod.intCast_eq_intCast_iff]
  exact e i t

theorem signed_rule (a : Sufficient (k+1) L) (pos : 0 < L) (h : k+1 ≤ N)
    (x : Congruent L R R') (y : Congruent L S S') :
    atLevel k (SG.project h ((SG.rule N).cost R S)) =
    atLevel k (SG.project h ((SG.rule N).cost R' S')) := by
  let q := Counting.index (k+1)
  obtain ⟨d,e⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_ne_zero (Nat.succ_ne_zero q) pos.ne')
  have v : q+1 ∣ d+1 := ⟨L,e.symm⟩
  have t : L ∣ d+1 := ⟨q+1,e.symm.trans (Nat.mul_comm _ _)⟩
  have r (P : Rect m n) (Q : Rect n m) :
      (SG.rule (k+1)).cost P Q =
      (SG.rule (k+1)).cost (ints (reduce d P)) (ints (reduce d Q)) :=
    (Counting.residues _ _ _ _ _ (SG.mod_down v _ _ (mod_reduce d P))
      (SG.mod_down v _ _ (mod_reduce d Q))).symm
  rw [read_rule,read_rule,r R S,r R' S']
  exact natural a (reduced x t) (reduced y t)

theorem sgmod (h : k+1 ≤ N)
    (x : Congruent (period (k+1)) R R') (y : Congruent (period (k+1)) S S') :
    atLevel k (SG.project h ((SG.rule N).cost R S)) =
    atLevel k (SG.project h ((SG.rule N).cost R' S')) :=
  signed_rule (sufficient _) (period_pos _) h x y

theorem nonnegative (h : k+1 ≤ N)
    (x : Congruent (period (k+1)) R (ints P)) (y : Congruent (period (k+1)) S (ints Q)) :
    atLevel k (SG.project h ((SG.rule N).cost R S)) =
    atLevel k ((SG.plan (k+1)).price (fun i => crossing i P Q)) := by
  rw [sgmod h x y,read_rule,SG.natural]

end WilliamsSSE.Paper.Sharp
end
