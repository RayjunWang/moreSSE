import Paper.TwoCuts

/-! # Moving the cut and restoring the integral graph -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Decoration
open Williams Williams.Rounding Williams.Crossing Matrix
open PowerSeries Rounding.Hub Phase Estimate Finset
variable {I J : Type} [Fintype I] [DecidableEq I] [DecidableEq J] [Fintype J]
variable {p : Matching I J} {U V : Finset J}
  {k N : ℕ} {r R f : ℝ} {A B D H : Matrix I I S} {L : I → S}
  {d e : J → ℕ} {s : Estimate.Scale} {α β : I → ℤ} {x y : I → ℝ}
  {P Q T : I → S} {z w : S}

open Bridge
theorem switch_chart (early : N < k) (h : Cut p L d e) (q : HubPole r R f z w)
    (a : Valid (hub z D P Q)) (u : Slow k P) (b : Slow k Q)
    (hi : 0 < k) (v : Radii s r R k) (n : (Fintype.card I:ℝ) ≤ s.L)
    (t : Estimate.Profile s r R k 7 15 α β H (leading f r P) (leading f r Q))
    (l : Zones α) (m : Zones β) (i : Separated p α) (j : Separated p β)
    (init : schur w D P Q = start L-H) (pol : ∀ i, IP (L i)) :
    ∃ D' T U, Passage k z w D P Q (p.shift d e X) (p.shift e d X)ᵀ D' T U ∧
      TwoCuts N p d e (hub z D P Q) (hub z D' T U) (p.shift d e X) (p.shift e d X)ᵀ ∧
      Ready s r R f k z w (L ∘ p.switch) D' T U := by
  have first := split_line h t v hi i j l m
  have second := collapse_line h ((split_profile t v i j univ univ d e).uniform l m) v hi
  rw [← Matrix.sub_mul,← Matrix.mul_sub,← init] at second
  rw [← init] at first
  have g := q.strong a (fun j => (t.left j).pos) (fun j => (t.right j).pos)
  have w₀ := scale_guard q.pos (first.upgrade g).1
  have w₁ := scale_guard q.pos (second.upgrade (first.upgrade g).2).1
  rw [boundary_scale q.pos,boundary_scale q.pos] at w₀
  rw [← mulVec_smul,← smul_vecMul,boundary_scale q.pos,boundary_scale q.pos] at w₁
  have edge := split_edges (w:=z) h early t v i j l m
  rw [← init] at edge
  obtain ⟨D',T,U,f₀,track⟩ := two_cuts a q.inv q.hr w₀ w₁ u b early edge
  rw [← transpose_mul,← Matching.form,← Matching.form] at f₀ track
  have f₁ := f₀.steps.valid.2
  have inc := preserved p d e q (at_entrance a) (at_entrance f₁) f₀.left
  have out := preserved p e d q (at_exit a) (at_exit f₁)
    (by rw [← transpose_transpose (p.shift e d X),mulVec_transpose];simpa using f₀.right)
  have tail := (shift_profile t v i j l m d e).safe (by decide) (by decide)
  rw [← inc,← out] at tail
  exact ⟨D',T,U,f₀,track,tail.prepared v q f₁ (by rw [f₀.eqn,init,h.shifted]) n
    (fun i => pol _) (fun i => (h.good _).2) f₀.late f₀.last⟩


variable {q : Board I} {z₀ : Z}

theorem switch_integral (early : N < k) (h : Cut p L d e) (pole : HubPole r R f (series z₀) w)
    (a : Valid (q.graph z₀)) (u : Slow k q.entrance) (b : Slow k q.exit)
    (hi : 0 < k) (v : Radii s r R k) (n : (Fintype.card I:ℝ) ≤ s.L)
    (t : Estimate.Profile s r R k 7 15 α β H
      (leading f r q.entrance) (leading f r q.exit))
    (l : Zones α) (m : Zones β) (i : Separated p α) (j : Separated p β)
    (init : schur w q.D q.entrance q.exit = start L-H) (pol : ∀ i, IP (L i)) :
    ∃ q' : Board I, Nonempty (Change k z₀ q' q (p.undo d e Polynomial.X)
        (p.shift e d Polynomial.X)ᵀ) ∧
      TwoCuts N p d e (q.graph z₀) (q'.graph z₀) (p.shift d e X) (p.shift e d X)ᵀ ∧
      Ready s r R f k (series z₀) w (L ∘ p.switch) q'.D q'.entrance q'.exit := by
  obtain ⟨D',T,U,g,tr,b₀⟩ := switch_chart early h pole a u b hi v n t l m i j init pol
  obtain ⟨q',rfl,rfl,rfl⟩ := restore_board g.steps.valid.2
  rw [← p.cast_shift,← p.cast_shift] at g
  exact ⟨q',Passage.change (C₂ := (p.shift e d Polynomial.X)ᵀ) (q := q) (q' := q')
    g pole.inv (p.undo_shift d e _) u b,tr,b₀⟩


end WilliamsSSE.Paper.Decoration
end
