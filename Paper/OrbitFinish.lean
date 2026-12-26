import Paper.OrbitAcceptance

/-! # Uniform finishing time for a returned phase -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Matrix Finset _root_.WilliamsSSE.Paper.Oscillation Perron Williams.PositiveDelay
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {P : Matrix J J ℕ} {A : Matrix I I ℕ} {w x : J → ℝ} {r : ℝ} {m n q k N : ℕ}
  {ι : J → I} {y : I → ℤ} {j : J} {z : ℂ}
open WilliamsSSE.Paper.Forms (Fits oneBit twoBit count)
variable {a b c K t d e : ℕ}

def finish (d e K q k a b c N : ℕ) :=
  let U := waiting k d * (N+1)
  d + U + mixTime e K q (exponent d a b c U)

theorem crossing_positive (p : Normal P r w x j)
    (s : ∀ i j, 0 < (P^q) i j) (g : ∀ i j, (P^q) i j ≤ K)
    (hA : ∀ i j, A i j ≤ 2^a) (hy : ∀ i, (y i).natAbs ≤ 2^b)
    (v : Drift P (phaseAt A y ι) N) (u : Fits k c) (b' : 2 ≤ k)
    (h : ∃ i, N ≤ i ∧ i ≤ waiting k (Fintype.card I)*(N+1) ∧
      Orbit.margin k ≤ scalarSeq A y ι w r i)
    (l : finish (Fintype.card I) (Fintype.card J) K q k a b c N ≤ t) :
    0 ≤ phaseAt A y ι t := by
  obtain ⟨i,o,f,y'⟩ := h
  let d := Fintype.card I
  let U := waiting k d*(N+1)
  let n := mixTime (Fintype.card J) K q (exponent d a b c U)
  have z := (tolerance b' u d a b U).trans (positive_observation p.weight b' y')
  have w' : 0 ≤ phaseAt A y ι (i+n) := by
    apply le_trans _ (v.steps o n)
    intro j'
    exact (reaches p s g (fun m => col_bound hA hy f ι m c) z j').le
  have endTime : i+n ≤ t := by
    change d+U+n ≤ t at l
    change i ≤ U at f
    omega
  exact v.later (by omega) w' endTime

theorem phase_complete (p : Normal P r w x j) (h : ∀ i j, P i j ≤ 2^a)
    (s : ∀ i j, 0 < (P^q) i j) (g : ∀ i j, (P^q) i j ≤ K)
    (hA : ∀ i j, A i j ≤ 2^a) (hy : ∀ i, (y i).natAbs ≤ 2^b)
    (u : Fits k c) (b' : phaseCost (Fintype.card I) (Fintype.card J) (2^a) (2^b) ≤ k)
    (v : Drift P (phaseAt A y ι) N) :
    (Accept A y ι w r ↔ EventuallyNonnegative (phaseAt A y ι)) ∧
    (Accept A y ι w r → ∀ t ≥ finish (Fintype.card I) (Fintype.card J) K q k a b c N,
      0 ≤ phaseAt A y ι t) := by
  obtain ⟨u',w'⟩ := phase_test p h s hA hy b' (v.rising p.weight)
  suffices z : Accept A y ι w r → ∀ t ≥ finish (Fintype.card I) (Fintype.card J) K q k a b c N,
      0 ≤ phaseAt A y ι t from ⟨⟨fun f => ⟨_,z f⟩,necessary p u'⟩,z⟩
  rintro (f|f) t t'
  · have o : Fintype.card I ≤ t := by unfold finish at t';dsimp only at t';omega
    rw [(zeros A y ι).2 f _ o]
  exact crossing_positive p s g hA hy v u ((phase_two ..).trans b') (w' f) t'

end WilliamsSSE.Paper.Orbit
end
