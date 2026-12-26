import Paper.FormsRank

/-! # Meeting a short-span gap at two neighboring gauges -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Forms
open Module WilliamsSSE.Lattice
variable {V ι : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {L : AddSubgroup V} {T : ι → Endo V} {a b c x y : Gauge V}
  {C R M B D t u : ℚ} {j n : ℕ} {p z : Endo V}

variable {W : Submodule ℚ V}

omit [FiniteDimensional ℚ V] in
theorem inflate (m : 2 ≤ M) (h : Choice T a W M p) :
    Choice T a W (4*M) p := ⟨h.retract,h.central,h.size.mono (by linarith)⟩

omit [FiniteDimensional ℚ V] in
theorem change_side (m : 2 ≤ M) (e : Gauge.Near 2 a b) (h : Choice T b W M p) :
    Choice T a W (4*M) p := by
  refine ⟨h.retract,h.central,fun x => ?_⟩
  have j := mul_le_mul_of_nonneg_left (e x).2 (show 0 ≤ M by linarith)
  linarith [(e (p x)).1,h.size x]

theorem common (m : 2 ≤ M) (b₂ : 2 ≤ B) (e : Gauge.Near 2 a b)
    (h : Rich L T C j B a) (q : Rich L T C j B b)
    (s : Low L a j M B) (r : Low L b j M B) :
    short L a B = short L b B :=
  le_antisymm ((short_mono (e.mono m) (by linarith)).trans (gap m b₂ q r))
    ((short_mono (e.symm.mono m) (by linarith)).trans (gap m b₂ h s))

omit [FiniteDimensional ℚ V] in
theorem split_side (m : 2 ≤ M) (e : Gauge.Near 2 a b)
    (s : Scale L a W t) (h : Choice T a W M p) (v : V) :
    a.split p t s.pos v ≤ 8*M*b v := by
  rw [Gauge.split_size]
  have j := mul_le_mul_of_nonneg_left (e v).1 (show 0 ≤ M by linarith)
  have d := mul_le_of_le_one_left (a.nonneg v) s.small
  have y := mul_le_mul_of_nonneg_right m (b.nonneg v)
  apply max_le <;> linarith [h.size v,b.nonneg v,(e v).1]

omit [FiniteDimensional ℚ V] in
theorem split_same (m : 2 ≤ M) (e : Gauge.Near 2 a b)
    (s : Scale L a W t) (r : Scale L b W u) (p : Endo V) (v : V) :
    a.split p t s.pos v ≤ 8*M*b.split p u r.pos v := by
  have d : 0 ≤ 8*M := by linarith
  rw [Gauge.split_size,Gauge.split_size,mul_max_of_nonneg _ _ d]
  apply max_le_max
  · exact (e _).1.trans (mul_le_mul_of_nonneg_right (by linarith) (b.nonneg _))
  calc
    _ ≤ (2*2*u)*(2*b v) :=
      mul_le_mul (s.compare r (by norm_num) e) (e v).1 (a.nonneg v) (by
        have := r.pos
        positivity)
    _ = 8*(u*b v) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg r.pos.le (b.nonneg _))

theorem Raise.gate_rich (m : 2 ≤ M) (b₂ : 2 ≤ B) (s : 0 ≤ C)
    (k : (finrank ℚ V:ℚ) ≤ M) (h : Rich L T C j B a) (e : Raise L T j M B a x) :
    Rich L T C (j+1) (gate M B) x := by
  cases e with
  | stay f => exact ⟨h.1,f.trans (Submodule.finrank_mono (widen _ _ (cover m b₂)))⟩
  | move _ v l => exact raised m b₂ s k h v (inflate m l)

theorem slide (m : 2 ≤ M) (b₂ : 2 ≤ B) (s : 0 ≤ C) (k : (finrank ℚ V:ℚ) ≤ M)
    (h : Rich L T C j B a) (r : Scale L a (short L a B) t)
    (d : Choice T a (short L a B) M p) (f : Choice T a (short L a B) (4*M) z) :
    Chain L T C (j+1) (larger M B) (a.split p t r.pos) (a.split z t r.pos) := by
  refine Path.map (fun v => a.split v t r.pos) ?_ ?_ (interpolate (inflate m d) f r.pos)
  · intro _ y
    have l := raised m b₂ s k h r y
    exact ⟨l.1,l.2.trans (Submodule.finrank_mono (widen _ _ (gate_le m b₂)))⟩
  exact fun _ _ _ _ e => (split_near e r.pos).symm

end WilliamsSSE.Paper.Forms
end
