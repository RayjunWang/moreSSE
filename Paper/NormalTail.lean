import Paper.NormalScale

/-! # High coefficients, the positive rank-one term and the analytic remainder -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Normalization
open Williams Williams.Rounding Williams.Crossing Williams.Rounding.Hub
open Estimate Duration PowerSeries
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {s : Scale} {r R f : ℝ} {w : Rounding.S}
  {n d m k l j p c N B T D : ℕ}
  {Z T₀ U : Scalar} {x : Sheet I}
  {H : Matrix I I Rounding.S} {a b : I → ℝ}


/-- The pole term truncated at the very first unrestricted coefficient. -/
def poleTerm (r : ℝ) (k : ℕ) (a b : I → ℝ) : Matrix I I Rounding.S :=
  Matrix.of fun i j => C (a i * b j) * tailSeries r k

structure HighPart (s : Scale) (r R : ℝ) (k : ℕ) (H : Matrix I I Rounding.S)
    (a b : I → ℝ) : Prop where
  left : ∀ i, s.val 1 (-120) ≤ a i ∧ a i ≤ s.val 1 20
  right : ∀ i, s.val 1 (-120) ≤ b i ∧ b i ≤ s.val 1 20
  weights : ∀ i j m, k ≤ m → s.val 2 (-300) ≤ part r (H i j) m ∧
      part r (H i j) m ≤ s.val 2 20
  jet : Vanish k H
  order : Vanish k (H - poleTerm r k a b)
  norm : Bound R (s.val 2 55) (H - poleTerm r k a b)

theorem high_board {B : Bridge.Board I} {z₀ : Rounding.S} {V : I → Rounding.S}
    (pol : HubPole r R f z₀ w) (vg : Rounding.Hub.Valid (hub z₀ B.D B.entrance B.exit))
    (ip : ∀ i, IP (V i)) (eq : schur w B.D B.entrance B.exit = Rounding.start V - H)
    (e : Radii s r R k) (dim : (Fintype.card I:ℝ) ≤ s.L)
    (g : SafeTail s r R k H (leading f r B.entrance) (leading f r B.exit))
    (u : ∀ i j n, part r (H i j) n ≤ s.val 2 20) :
    HighPart s r R k H (leading f r B.entrance) (leading f r B.exit) := by
  refine ⟨fun i => ⟨g.min₁ i,g.max₁ i⟩,fun i => ⟨g.min₂ i,g.max₂ i⟩,
    fun i j n h => ⟨g.margin i j n h,u i j n⟩, g.vanish, g.vanish.sub ?_,?_⟩
  · intro i j
    change Deep k (C _ * tailSeries r k)
    rw [mul_comm]
    exact (tail_deep r k).mul_right _
  have cell := fun i j => e.remove (g.clear i j)
    (Estimate.residue pol vg ip eq i j) (g.product i j)
  refine (from_entries (s.nonneg 2 54) (A := H -
    poleTerm r k (leading f r B.entrance) (leading f r B.exit)) cell).relax ?_
  rw [← s.base] at dim
  exact s.product (Nat.cast_nonneg _) dim le_rfl (by decide)

theorem high (v : Renewal s r R f (lift Z () ()) w m) (e : Radii s r R k)
    {α β : I → ℤ}
    (q : Profile s r R k 6 14 α β (highPart k x Z) (leading f r x.board.entrance)
      (leading f r x.board.exit))
    (u : Zones α) (b : Zones β) (h : Fit k d p c T₀ U x)
    (z : Duration.Valid Z) (w₁ : Standard l k x.D)
    (dim : (Fintype.card I:ℝ) ≤ s.L) :
    HighPart s r R k (highPart k x Z) (leading f r x.board.entrance)
      (leading f r x.board.exit) := by
  have a := q.uniform u b
  have g := a.safe (by decide) (by decide)
  have pol := v.pole
  rw [← center_eq z] at pol
  apply high_board (B := x.board) pol (h.graph z) (basic_ip _ _)
    (split_schur h w₁ z v.pole.inv) e dim g
  intro i j n
  exact (le_abs_self _).trans (((a.cells i j).peak.parts n).trans
    (s.mono _ (by unfold level; decide)))

end WilliamsSSE.Paper.Normalization
end
