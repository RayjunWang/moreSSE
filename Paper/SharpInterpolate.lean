import Paper.SharpInputs

/-! # An evaluation on signed rectangles from entries between zero and the chosen period -/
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

variable {N : ℕ}

theorem replace (a : L ∣ h+1) (R : Rect m n) :
    Congruent L R (ints (reduce h R)) := by
  intro i t
  rw [← ZMod.intCast_eq_intCast_iff,entry,Int.cast_natCast,reduced_entry a]

theorem interpolate (u : j+1 ≤ N) (R : Rect m n) (S : Rect n m) :
    evaluate j (sample j) (inputs R S) = atLevel j (SG.project u ((SG.rule N).cost R S)) := by
  obtain ⟨h,e⟩ := Nat.exists_eq_succ_of_ne_zero (period_pos (j+1)).ne'
  have a : period (j+1) ∣ h+1 := dvd_of_eq e
  have p := replace a R
  have q := replace a S
  have eq : ∀ i, inputs R S i ≡ inputs (ints (reduce h R)) (ints (reduce h S)) i
      [ZMOD period (j+1)] := by
    rintro (i|i)
    · exact p _ _
    exact q _ _
  rw [sgmod u p q,read_rule]
  unfold evaluate
  rw [series_congr _ (sufficient _) eq]
  exact interpolate_natural j _ _

theorem interpolate_grid (u : j+1 ≤ N) (R : Rect m n) (S : Rect n m)
    (F : (Slot m n → ℕ) → Fin (j+1))
    (e : ∀ v, (∀ i, v i ≤ j+1) → F v = sample j v) :
    evaluate j F (inputs R S) = atLevel j (SG.project u ((SG.rule N).cost R S)) := by
  rw [← interpolate]
  exact grid e _ _ _ (fun _ => Nat.zero_le _)

end WilliamsSSE.Paper.Sharp
end
