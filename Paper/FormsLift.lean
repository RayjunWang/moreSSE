import Paper.FormsEdge

/-! # A bounded chain at each rank -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Forms
open Module WilliamsSSE.Lattice
variable {V ι : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {L : AddSubgroup V} {T : ι → Endo V} {a b c x y : Gauge V}
  {C R M B D t u : ℚ} {j n : ℕ} {p z : Endo V}

theorem neighbors (m : 2 ≤ M) (b₂ : 2 ≤ B) (s : 0 ≤ C) (k : (finrank ℚ V:ℚ) ≤ M)
    (h : Rich L T C j B a) (q : Rich L T C j B b) (e : Gauge.Near 2 a b)
    (f : Raise L T j M B a x) (g : Raise L T j M B b y) :
    Chain L T C (j+1) (larger M B) x y := by
  have fx := f.gate_rich m b₂ s k h
  have gy := g.gate_rich m b₂ s k q
  have t : 1 ≤ 8*M := by linarith
  cases f with
  | stay i =>
    cases g with
    | stay y => exact link s t fx.1 gy fun v =>
        (e v).1.trans (mul_le_mul_of_nonneg_right (by linarith) (b.nonneg _))
    | move _ l z =>
      exact (link s t gy.1 fx (split_side m e.symm l z)).reverse (fun _ _ l => l.symm)
  | move r w z =>
    cases g with
    | stay i => exact link s t fx.1 gy (split_side m e w z)
    | @move p t' k' v u =>
      have eq := common m b₂ e h q r k'
      have v' : Scale L b (short L a B) t' := eq.symm ▸ v
      have y' : Choice T a (short L a B) (4*M) p := by
        rw [eq]
        exact change_side m e u
      have path := slide m b₂ s k h w z y'
      exact path.join (link s t path.ends.2.1 gy (split_same m e w v' p))

theorem rise_path (h : Model L T) (q : Splits T C R) (v : Threshold V C R M)
    (b₂ : 2 ≤ B) (l : j < finrank ℚ V) (r : Chain L T C j B a b)
    (f : Raise L T j M B a x) (g : Raise L T j M B b y) :
    Chain L T C (j+1) (larger M B) x y :=
  Path.lift (fun _ z => available h q v b₂ l z)
    (fun _ _ _ _ => neighbors v.two b₂ v.positive v.rank) r f g

def radius (M B : ℚ) (j : ℕ) := ((8*M)^2)^j * B

theorem base_le (m : 2 ≤ M) (b₂ : 2 ≤ B) (j : ℕ) : B ≤ radius M B j :=
  le_mul_of_one_le_left (by linarith) (one_le_pow₀ (one_le_pow₀ (by linarith)))

theorem radius_next (M B : ℚ) (j : ℕ) :
    radius M B (j+1) = larger M (radius M B j) := by
  unfold radius larger gate
  rw [pow_succ']
  ring

omit [FiniteDimensional ℚ V] in
theorem fix (m : 2 ≤ M) (b₂ : 2 ≤ B) (e : short L a B = ⊤) (l : j < finrank ℚ V) :
    Raise L T j M (radius M B j) a a := by
  have r := base_le m b₂ j
  have w := widen L a (r.trans (basic m (b₂.trans r)))
  rw [e] at w
  exact .stay (by rw [top_unique w,finrank_top];exact l)

end WilliamsSSE.Paper.Forms
end
