import Paper.ResiduePower

/-! # Steering a perturbation through the valid relative symbols -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Residues
open Williams Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Symbols Layers Matrix Finset
open scoped Fin.CommRing Fin.NatCast
variable {N d m n j p q k s r : ℕ} {R : Type} [CommRing R]
    {x y z t a b : RingAt N} {h : 0 < N}

theorem divide (g : Permitted h x y) (hp : 0 < p)
    (u : (p:RingAt N)^(s+1) ∣ x) : Multiple (p^s) (digit h x y) := by
  obtain ⟨t,rfl⟩ := u
  have w : Permitted h t y := by
    unfold Permitted at g ⊢
    rw [mul_assoc,map_mul,map_pow,map_natCast] at g
    exact (mul_eq_zero.mp g).resolve_left (by positivity)
  exact divisible w p s

theorem left (g : Permitted h x y) (v : Permitted h z y) (hp : 0 < p)
    (u : (p:RingAt N)^(s+1) ∣ z-x) :
    Multiple (p^s) (digit h z y - digit h x y) := by
  rw [digit_difference g v]
  exact divide ((g.diff v).mul _) hp (dvd_mul_of_dvd_right u _)

theorem right (g : Permitted h x y) (v : Permitted h x t) (hp : 0 < p)
    (u : (p:RingAt N)^(s+1) ∣ t-y) :
    Multiple (p^s) (digit h x t - digit h x y) := by
  rw [digit_skew g,digit_skew v,show -digit h t x - -digit h y x = -(digit h t x - digit h y x) by abel]
  exact (left g.symm v.symm hp u).neg

theorem perturb (g : Permitted h x y) (v : Permitted h z t) (hp : 0 < p)
    (u : (p:RingAt N)^(s+1) ∣ z-x) (w : (p:RingAt N)^(s+1) ∣ t-y) :
    Multiple (p^s) (digit h z t - digit h x y) := by
  by_cases c : Permitted h z y
  · rw [← sub_add_sub_cancel (digit h z t) (digit h z y) (digit h x y)]
    exact (right c v hp w).add (left g c hp u)
  have d : Permitted h x t :=
    Permitted.either.mpr (Or.inl ((Permitted.either.mp g).resolve_right
      (fun r => c (Permitted.either.mpr (Or.inr r)))))
  rw [← sub_add_sub_cancel (digit h z t) (digit h x t) (digit h x y)]
  exact (left d v hp u).add (right g d hp w)

end WilliamsSSE.Paper.Residues
end
