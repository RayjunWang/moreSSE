import Paper.DilationPairs

/-! # A nonzero fourth coordinate after doubling -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Dilation
open Williams Williams.StationaryTriangles Matrix Patterns Signed Orders Periods
open scoped Fin.CommRing Fin.NatCast
variable {m n d N k j c : ℕ} [NeZero m] [NeZero d]
open Bridge Williams.PositiveDelay Polynomial
open Decoration Orbits
variable {q p r i : ℕ} [NeZero q]
variable {G : Type} [AddCommGroup G] {hn : 0 < N}

theorem fourth_level : SG.level 4 (motion 2 2) 4 = 0 := by
  have e := colour_index (m:=2) (d:=4) (q:=4) (r:=2) Nat.prime_two rfl
    (dvd_refl _) (by decide) 2
  have h : (move 2 2 4).index = 0 := (Fin.cast_val_eq_self _).symm.trans e
  change SG.rotation 4 4 (move 2 2 4).index +
    Orbits.sign (SG.sign 4 4) (move 2 2 4).perm = _
  rw [h,map_zero,vanish_sign (by decide),lonely,zero_add]

theorem second_level : SG.level 4 (motion 2 2) 2 = 2 • generator 4 4 := by
  change SG.rotation 4 2 (move 2 2 2).index + Orbits.sign (SG.sign 4 2) exchange = _
  rw [self_index,show ((↑(2^2 : ℕ)) : Fin 2) = 0 by decide,map_zero,zero_add,
    swap_price (SG.sign 4 2) (SG.twice _ _),SG.link,half_gen,vanish_sign (by decide),add_zero]

theorem twice_two (h : 0 < 4) : action h 2 (generator 4 2) = 2 • generator 4 4 := by
  rw [on_generator h 2 (by decide),SG.price_eq,Fin.sum_univ_four]
  change SG.level 4 (motion 2 2) 1 + SG.level 4 (motion 2 2) 2 +
    SG.level 4 (motion 2 2) 3 + SG.level 4 (motion 2 2) 4 = _
  rw [absent 2 4 (d:=1) (m:=2) (by decide),absent 2 4 (d:=3) (m:=2) (by decide),
    second_level,fourth_level,zero_add,add_zero,add_zero]

theorem detect_generator (b : 0 < m) {a : ℕ}
    (h : a • generator m m ∈ away p _) : ∃ t : ℕ, p.Coprime t ∧ m ∣ t*a := by
  obtain ⟨t,e,s⟩ := h
  refine ⟨t,e,?_⟩
  rw [← mul_smul,generator,← map_nsmul,nsmul_one] at s
  have r : Function.Injective (SG.rotation m m) := by
    obtain _|m := m
    · omega
    intro x y u
    simpa [SG.rotation,SG.transfer] using congrFun u ⟨m,Nat.lt_succ_self _⟩
  exact Fin.natCast_eq_zero.mp (r (s.trans (map_zero _).symm))

theorem necessary (pp : Nat.Prime p) (b : p ≤ N) (h : PrimaryZero hn p c) : p ∣ c := by
  let _ : NeZero p := ⟨pp.ne_zero⟩
  have e := lower pp.one_lt b h p pp.one_lt
  rw [top _ pp.one_lt] at e
  obtain ⟨t,k,v⟩ := detect_generator pp.pos e
  exact pp.dvd_of_dvd_pow (k.dvd_of_dvd_mul_left v)

theorem necessary_four (b : 4 ≤ N) (h : PrimaryZero hn 2 c) : 4 ∣ c := by
  obtain ⟨s,rfl⟩ := necessary Nat.prime_two (by omega) h
  have e := lower (by decide : 1 < 4) b h 2 (by decide)
  rw [mul_comm 2 s,← compose,twice_two,map_nsmul,top _ (by decide),← mul_smul] at e
  obtain ⟨t,k,v⟩ := detect_generator (by decide) e
  have w : 2 ∣ t*s^4 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
    (by rw [show 2*(t*s^4)=t*(2*s^4) by ring];exact v)
  exact Nat.mul_dvd_mul (dvd_refl 2) (Nat.prime_two.dvd_of_dvd_pow (k.dvd_of_dvd_mul_left w))

end WilliamsSSE.Paper.Dilation
end
