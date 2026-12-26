import Paper.SharpEntries

/-! # Bounding the label degree at one level of the sign and gyration vector -/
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

variable {P' : Mat m n} {Q' : Mat n m}

theorem sign_vanish (h : k+1 < d+d) [NeZero d] :
    atLevel k (SG.sign (k+1) d)=0 := by
  rw [SG.link,SG.outside _ _ h,SG.beyond _ _ h,AddMonoidHom.zero_apply,zero_add,map_zero]

theorem on_sign (a : Sufficient (k+1) L) (d : ℕ) [NeZero d]
    (x : ∀ i t, P i t ≡ P' i t [MOD L]) (y : ∀ t i, Q t i ≡ Q' t i [MOD L]) :
    Orbits.sign (atLevel k (SG.sign (k+1) d)) (crossing d P Q).iso.perm =
    Orbits.sign (atLevel k (SG.sign (k+1) d)) (crossing d P' Q').iso.perm := by
  by_cases h : k+1 < d+d
  · rw [sign_vanish h,LowPeriods.sign_zero,LowPeriods.sign_zero]
  rw [← (aligned d P Q).inversion_total,← (aligned d P' Q').inversion_total]
  exact weight_entries a _ (by simpa only [Fintype.card_sum,Fintype.card_fin] using le_of_not_gt h) x y

theorem on_rotation (a : Sufficient (k+1) L) (d : ℕ) [NeZero d] (e : d ≤ k+1)
    (x : ∀ i t, P i t ≡ P' i t [MOD L]) (y : ∀ t i, Q t i ≡ Q' t i [MOD L]) :
    atLevel k (SG.rotation (k+1) d (crossing d P Q).iso.index) =
    atLevel k (SG.rotation (k+1) d (crossing d P' Q').iso.index) := by
  let r := (atLevel k).comp (SG.rotation (k+1) d)
  have z := weight_entries a (Orders.rotation (fun i => r (-i)))
    (by simpa only [Fintype.card_fin] using e) x y
  rw [(aligned d P Q).rotation_total r,(aligned d P' Q').rotation_total r] at z
  exact z

theorem natural (a : Sufficient (k+1) L)
    (x : ∀ i t, P i t ≡ P' i t [MOD L]) (y : ∀ t i, Q t i ≡ Q' t i [MOD L]) :
    atLevel k ((SG.rule (k+1)).cost (ints P) (ints Q)) =
    atLevel k ((SG.rule (k+1)).cost (ints P') (ints Q')) := by
  rw [SG.natural,SG.natural,SG.price_eq,SG.price_eq,map_sum,map_sum]
  apply sum_congr rfl;intro i _
  rw [level,level,on_sign a _ x y,on_rotation a _ i.isLt x y]

end WilliamsSSE.Paper.Sharp
end
