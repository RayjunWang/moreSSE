import Paper.TrackingReverse

/-! # Tracking on every sufficiently fine partition -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Tracking
open Williams Williams.Rounding Williams.Rounding.Numerical Filter
variable {I : Type} [Fintype I] [DecidableEq I] {r d e a δ : ℝ} {m k : ℕ}
  {F H : ℝ → (Matrix I I Rounding.S)ˣ} {X Y : (Matrix I I Rounding.S)ˣ}
  {t : ℕ → ℝ}
local notation "J" => Set.Icc (0:ℝ) 1
local notation "G" => (Matrix I I Rounding.S)ˣ

theorem left (z : Budget r k (Fintype.card I)) (ok : Allows z) (s : I)
    (p : Rounding.Elementary k X) (h : WeightedPath r k F X) :
    ∃ δ > 0, ∀ m t, Partition m t → Fine m t δ → ∀ l : ℕ, ∀ b > 0,
      Draw r k (12*z.a) (fun i => F (t i)) (Reversible r k l b) 0 1 m X := by
  obtain ⟨w,rfl⟩ := p
  obtain ⟨d,h₁,g⟩ := h.bounded z.pos.le
  let D := max d ((2:ℝ)^w.length)
  have hd : 0 < D := zero_lt_one.trans_le (h₁.trans (le_max_left _ _))
  have ha := stride_pos z.pos k hd
  obtain ⟨δ,hδ,hg⟩ := strand z.pos.le h h₁ g ha
  obtain ⟨N,v⟩ := eventually_atTop.1
    (Arc.fine z.pos.le z.lt.le z.depth ha w (le_max_right d _))
  obtain ⟨δ₁,hδ₁,hn⟩ := long N
  refine ⟨min δ δ₁,lt_min hδ hδ₁,?_⟩
  intro m t q f l b hb
  obtain ⟨V,W,u,v₀,v₁,w₀,w₁,steps,segments⟩ :=
    v m (hn m t q (f.relax (min_le_right _ _)))
  have a := hg m t q (f.relax (min_le_left _ _))
  have eq : F (t m) = run w := by rw [q.last,h.last]
  have eq₀ : F (t 0) = 1 := by rw [q.first,h.first]
  rw [← eq]
  exact track_disk z ok s hd (a.relax (le_max_left _ _)) u eq₀ v₀
    (v₁.trans eq.symm) w₀ (w₁.trans eq.symm) steps segments l hb

end WilliamsSSE.Paper.Tracking
end
