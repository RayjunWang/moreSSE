import SSE

/-! # Connecting rational gauges while retaining a uniform factor two on every edge -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Forms
open Module WilliamsSSE.Lattice
variable {V ι : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {L : AddSubgroup V} {T : ι → Endo V} {a b c x y : Gauge V}
  {C R M B D t u : ℚ} {j n : ℕ} {p z : Endo V}

abbrev Chain (L : AddSubgroup V) (T : ι → Endo V) (C : ℚ) (j : ℕ) (B : ℚ) :=
  Path (Rich L T C j B) (Gauge.Near 2)

omit [FiniteDimensional ℚ V] in
theorem transport (d : 0 ≤ D) (h : ∀ v, a v ≤ D*b v) :
    short L b B ≤ short L a (D*B) :=
  Submodule.span_le.mpr fun v e => member e.1 ((h v).trans (mul_le_mul_of_nonneg_left e.2 d))

theorem half (s : 0 ≤ C) (d : 0 ≤ D) (r : Regular L T C a) (q : Regular L T C b)
    (e : j ≤ finrank ℚ (short L c B)) (h : ∀ v, a v ≤ D*c v) (l : ∀ v, b v ≤ D*c v) :
    Chain L T C j (D*B) (bridge a b 0) a := by
  obtain ⟨k,w⟩ := bridge_end a b
  have f (n : ℕ) (v : V) : bridge a b n v ≤ D*c v := by
    rw [bridge_size]
    exact max_le (h v) ((div_le_self (b.nonneg v) (one_le_pow₀ (by norm_num))).trans (l v))
  have g : Chain L T C j (D*B) (bridge a b 0) (bridge a b k) :=
    Path.walk (bridge a b) k
      (fun i _ => ⟨r.bridge q s i,e.trans (Submodule.finrank_mono (transport d (f i)))⟩)
      (Gauge.Near.refl _ (by norm_num)) (fun i _ => bridge_near a b i)
  rwa [w] at g

theorem link (s : 0 ≤ C) (d : 1 ≤ D) (r : Regular L T C a) (q : Rich L T C j B b)
    (h : ∀ v, a v ≤ D*b v) : Chain L T C j (D*B) a b := by
  have t (v : V) := le_mul_of_one_le_left (b.nonneg v) d
  have y := half s (zero_le_one.trans d) r q.1 q.2 h t
  rw [bridge_zero] at y
  exact (y.reverse (fun _ _ v => v.symm)).join (half s (zero_le_one.trans d) q.1 r q.2 t h)

end WilliamsSSE.Paper.Forms
end
