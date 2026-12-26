import Paper.SaturationEdges

/-! # Comparing the signed presentation with its nonnegative finite section -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Saturation
open Williams Williams.Components Williams.PositiveDelay Matrix
open Williams.Rounding Williams.Crossing Williams.Rounding.Hub WilliamsSSE.Bridge
open Signed (Mat)
variable {m n N k : ℕ} {A : Mat m m} {I : Type} [Fintype I] [DecidableEq I]
  {s : Estimate.Scale} {r R f : ℝ} {z : Z} {w : S} {L : I → Z}
  {M : Type} [AddCommGroup M] [Module Z M] {u : Fin m → M}

open PowerSeries Filter Williams.Subdivision
variable {p q : Board I} {D B T E : Matrix I I S}
  {P Q U Y : I → S} {z₀ : S} {x y : I → ℝ} {a b l : ℝ}

variable {d : ℕ}

theorem section_eq (u : (1-z₀)*w = 1) (T D : Matrix I I S) (P Q : I → S) (d : ℕ) :
    upper T (T *ᵥ w • P - chop d (T *ᵥ w • P)) * hub z₀ D P Q =
      sectionAt z₀ d (T * schur w D P Q) (T *ᵥ w • P) (w • Q) *
        lowerBlock 1 (chop d (w • Q) - w • Q) := by
  rw [sectionAt,← Phase.direct_eq]
  apply Phase.from_schur u
  · rw [Phase.direct_schur u,Matrix.mul_one]
  · rw [Phase.restore u]
  · rw [Phase.restore u,vecMul_one]

theorem cut_at (i : I) (hr : 0 < r) {V : Matrix I I Z}
    (u : (1-series z)*w=1) (v : Slow k p.entrance) (b : Slow k p.exit)
    (t : Passage r (series z) (castM V * schur w p.D p.entrance p.exit)
      (castM V *ᵥ w • p.entrance) (w • p.exit))
    (c : High r k a (castM V * schur w p.D p.entrance p.exit)) (ha : 0 < a) :
    ∃ q : Board I, Nonempty (Cut k p q z V i) := by
  obtain ⟨d,l,g⟩ := ((eventually_ge_atTop (k+2)).and (t.data.finite_cut hr t.chart)).exists
  obtain ⟨q,h⟩ := restore_cut g
  obtain ⟨x,hx,dx⟩ := finite_row t.data.entry (Slow.move (slow_scale v w) _) (d:=d) (by omega)
  obtain ⟨y,hy,dy⟩ := finite_row t.data.exit (slow_scale b w) (d:=d) (by omega)
  refine ⟨q,⟨Matrix.of (fun i _ => x i),Matrix.of (fun _ j => -y j),?_,fun i _ => dx i,
    fun _ j => ?_,by rw [h];exact g,returns_star i hr t g h c ha l u⟩⟩
  · apply Phase.boards_inj
    rw [read_mul,read_mul,read_left,read_right,Board.read_matrix,Board.read_matrix]
    change upper (castM V) (series ∘ x) * p.graph z =
      q.graph z * lowerBlock (castM 1) (series ∘ fun j => -y j)
    have eq : (series ∘ fun j => -y j) = -(series ∘ y) := funext fun j => map_neg _ _
    rw [hx,h,cast_one,eq,hy,neg_sub]
    exact section_eq u _ _ _ _ _
  change Williams.Restriction.Truncation.reduce k (-y j) = 0
  rw [map_neg,dy,neg_zero]

end WilliamsSSE.Paper.Saturation
end
