import Paper.ComparisonSelf

/-! # Signed coordinates of the exchange of two cycles -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Cycles
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer Williams.StationaryTriangles
open WilliamsSSE.Bridge WilliamsSSE.Rotation WilliamsSSE.Detection
open Matrix Polynomial Filter WilliamsSSE.Delay
variable {N k m d l : ℕ} {I : Type} [Fintype I] [DecidableEq I] {e : I ↪ ℕ}
  {M : Type} [AddCommGroup M] [Module Z M]

/-- The generators in the paper have sign opposite to a rotation. -/
def generator (N d : ℕ) [NeZero d] : SG.Vector N := -SG.rotation N d 1

theorem in_symbols (h : 0 < N) (i : ℕ) (pos : 0 < i) :
    (Layers.encode h (generator N (i+1))).val =
      Symbols.ds (tau N ^ i) (tau N) (geometric (tau N * tau N ^ i) N) :=
  Layers.symbol_basis h i pos

theorem one (N : ℕ) : generator N 1 = 0 := by
  rw [generator,show (1:Fin 1)=0 by decide,map_zero,neg_zero]

theorem late [NeZero d] (t : N < d) : generator N d = 0 := by
  rw [generator,SG.outside _ _ t]
  exact neg_zero

theorem generator_eq {d u : ℕ} [NeZero d] [NeZero u] (e : d=u) :
    generator N d = generator N u := by subst u; rfl

open scoped Fin.NatCast Fin.CommRing

theorem half [NeZero d] :
    SG.rotation N (d+d) (Orbits.half (d+d)) = d • generator N (d+d) := by
  rw [generator,smul_neg,← map_nsmul,nsmul_one]
  have p := NeZero.pos d
  have e : (d : Fin (d+d)) = Orbits.half (d+d) := by
    apply Fin.ext
    rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
    change d = (d+d)/2
    omega
  rw [e,← map_neg]
  exact congrArg _ (eq_neg_of_add_eq_zero_left (SG.half_twice d))

/-- The finite sum may run past the cutoff, as terms with larger
periods are zero. -/
theorem series [NeZero d] (t : N < 2^l*d) :
    SG.sign N d = ∑ i ∈ Finset.range l, (2^i*d) • generator N (2^(i+1)*d) := by
  induction l generalizing d with
  | zero =>
    rw [pow_zero,one_mul] at t
    rw [SG.beyond N d t,Finset.range_zero,Finset.sum_empty]
  | succ l ih =>
    have a (i : ℕ) : 2^i*(d+d) = 2^(i+1)*d := by rw [pow_succ]; ring
    rw [SG.link N d,half,ih (d:=d+d) (by rwa [a]),Finset.sum_range_succ']
    rw [add_comm]
    rw [pow_zero,one_mul]
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro i _
      exact congrArg₂ (fun (u : ℕ) (v : SG.Vector N) => u • v) (a i) (generator_eq (a (i+1)))
    exact congrArg (fun v : SG.Vector N => d • v) (generator_eq (by ring))

end WilliamsSSE.Paper.Cycles
end
