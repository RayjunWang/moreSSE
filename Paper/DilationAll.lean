import Paper.DilationCriterion

/-! # Simultaneous annihilation for any common multiple -/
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

def Multiple (N c : ℕ) := ∀ a, 0 < a → a ≤ N → a ∣ c

theorem all_zero (hn : 0 < N) (b : Multiple N c) (v : SG.Vector N) :
    action hn c v = 0 := by
  funext i
  let d := i.val + 1
  have hd : 0 < d := Nat.succ_pos _
  apply Fin.ext
  change (action hn c v i).val = 0
  have h : d ∣ (action hn c v i).val := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p k pp u
    by_cases k0 : k = 0
    · simp [k0]
    have a : p ≤ N := le_trans (Nat.le_of_dvd hd ((dvd_pow_self p k0).trans u)) i.isLt
    have w : p ^ weight p N ∣ c := by
      unfold weight
      split
      · rename_i e
        rw [e.1]
        exact b 4 (by decide) e.2
      rw [pow_one]
      exact b p pp.pos a
    have z := (criterion pp).mp ((sharp hn pp a c).mpr w) v
    obtain ⟨n,h,t⟩ := z
    apply ((pp.pow_dvd_iff_dvd_ordProj hd.ne').mp u).trans
    exact (away_fin pp (action hn c v i)).mp ⟨n,h,congrFun t i⟩
  exact Nat.eq_zero_of_dvd_of_lt h (action hn c v i).isLt

theorem kills (hn : 0 < N) (b : Multiple N c) {z : St (RingAt N)}
    (h : Relative (aug hn) z) : push (scale c N) z = 1 := by
  obtain ⟨v,e⟩ := (Layers.encode_bijective hn).2 ⟨z,h⟩
  have w : (Layers.encode hn v).val = z := congrArg Subtype.val e
  rw [← w,← action_spec,all_zero hn b,Layers.encode_zero]
  rfl

end WilliamsSSE.Paper.Dilation
end
