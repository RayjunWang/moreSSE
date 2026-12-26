import Paper.DilationOdd

/-! # The exceptional exponent at two -/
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

def double (G : Type) [AddCommGroup G] : G →+ G where
  toFun x := x+x
  map_zero' := zero_add _
  map_add' _ _ := add_add_add_comm _ _ _ _

theorem twice_away (pc : 2 ∣ c) (r : 1 < m) :
    2 • action hn c (generator N m) ∈ away 2 _ := by
  rw [two_smul]
  exact image (hn:=hn) (double _) Nat.prime_two pc r
    (fun d _ _ => by
      change SG.sign N d + SG.sign N d ∈ _
      rw [SG.twice]
      exact (away 2 _).zero_mem)

theorem half_gen (d : ℕ) [NeZero d] :
    SG.rotation N (d+d) (Orbits.half (d+d)) = d • generator N (d+d) := by
  rw [generator,← map_nsmul,nsmul_one]
  congr 1
  apply Fin.ext
  rw [Fin.val_natCast,Nat.mod_eq_of_lt (by have := NeZero.pos d; omega)]
  exact show (d+d)/2 = d by omega

theorem sign_away (pc : 2 ∣ c) (d : ℕ) [NeZero d] (e : 2 ∣ d) :
    action hn c (SG.sign N d) ∈ away 2 _ := by
  have k := NeZero.pos d
  by_cases h : d ≤ N
  · rw [SG.link,half_gen,map_add,map_nsmul]
    apply (away 2 _).add_mem _ (sign_away pc (d+d) (dvd_add e e))
    have t := twice_away (hn:=hn) pc (m:=d+d) (by omega)
    obtain ⟨m,hm⟩ := e
    rw [show d • action hn c (generator N (d+d)) =
      m • (2 • action hn c (generator N (d+d))) by rw [← mul_smul,mul_comm m,← hm]]
    exact (away 2 _).nsmul_mem t _
  rw [SG.beyond _ _ (by omega),map_zero]
  exact (away 2 _).zero_mem
termination_by N + 1 - d
decreasing_by omega

theorem even (pc : 4 ∣ c) : PrimaryZero hn 2 c := by
  obtain ⟨k,rfl⟩ := pc
  apply test Nat.prime_two
  intro m _ e
  have w : 1 < m := Nat.le_of_dvd (NeZero.pos m) e
  rw [show 4*k=2*(2*k) by omega,← compose]
  exact image (action hn 2) Nat.prime_two (dvd_mul_right 2 _) w
    (fun d _ v => sign_away (dvd_refl _) d (e.trans v))

end WilliamsSSE.Paper.Dilation
end
