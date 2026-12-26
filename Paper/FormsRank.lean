import Paper.FormsBridge

/-! # A rank increase with a threshold linear in the current radius -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Forms
open Module WilliamsSSE.Lattice
variable {V ι : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {L : AddSubgroup V} {T : ι → Endo V} {a b c x y : Gauge V}
  {C R M B D t u : ℚ} {j n : ℕ} {p z : Endo V}

def gate (M B : ℚ) := 8*M*B
def larger (M B : ℚ) := (8*M)*gate M B

theorem basic (m : 2 ≤ M) (b : 2 ≤ B) : B ≤ M*B :=
  le_mul_of_one_le_left (by linarith) (by linarith)

theorem cover (m : 2 ≤ M) (b : 2 ≤ B) : M*B ≤ gate M B :=
  mul_le_mul_of_nonneg_right (by linarith) (by linarith)

theorem gate_le (m : 2 ≤ M) (b : 2 ≤ B) : gate M B ≤ larger M B :=
  le_mul_of_one_le_left (by unfold gate; have : 0 ≤ M := by linarith
                            have : 0 ≤ B := by linarith
                            positivity) (by linarith)

theorem estimate (m : 2 ≤ M) (b : 2 ≤ B) (k : t ≤ M) :
    2 + 2*(4*M)+t*B ≤ gate M B := by
  have w := mul_le_mul_of_nonneg_right k (show 0 ≤ B by linarith)
  have l := mul_le_mul_of_nonneg_left b (show 0 ≤ M by linarith)
  unfold gate
  linarith

theorem raised (m : 2 ≤ M) (b₂ : 2 ≤ B) (s : 0 ≤ C) (k : (finrank ℚ V:ℚ) ≤ M)
    (h : Rich L T C j B a) (r : Scale L a (short L a B) t)
    (d : Choice T a (short L a B) (4*M) p) :
    Rich L T C (j+1) (gate M B) (a.split p t r.pos) := by
  have v := r.enlarge (by linarith) (by linarith : 0 ≤ 4*M) d.retract d.size
    ((basic m b₂).trans (cover m b₂)) (estimate m b₂ k)
  exact ⟨r.regular h.1 s d.retract d.central,
    Nat.lt_of_le_of_lt h.2 (Submodule.finrank_lt_finrank_of_lt v)⟩

def Low (L : AddSubgroup V) (a : Gauge V) (j : ℕ) (M B : ℚ) :=
  finrank ℚ (short L a (M*B)) ≤ j

theorem gap (m : 2 ≤ M) (b₂ : 2 ≤ B) (h : Rich L T C j B a) (g : Low L a j M B) :
    Gap L a B (M*B) := by
  by_contra e
  have v := Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_not_ge (widen L a (basic m b₂)) e)
  exact (not_lt_of_ge (le_trans g h.2)) v

inductive Raise (L : AddSubgroup V) (T : ι → Endo V) (j : ℕ) (M B : ℚ)
    (a : Gauge V) : Gauge V → Prop where
  | stay (high : j+1 ≤ finrank ℚ (short L a (M*B))) : Raise L T j M B a a
  | move {p : Endo V} {t : ℚ} (low : Low L a j M B)
      (s : Scale L a (short L a B) t) (e : Choice T a (short L a B) M p) :
      Raise L T j M B a (a.split p t s.pos)

theorem available (h : Model L T) (q : Splits T C R) (v : Threshold V C R M)
    (b₂ : 2 ≤ B) (l : j < finrank ℚ V) (s : Rich L T C j B a) :
    ∃ b, Raise L T j M B a b := by
  by_cases i : j+1 ≤ finrank ℚ (short L a (M*B))
  · exact ⟨a,.stay i⟩
  have w : Low L a j M B := le_of_not_gt i
  have k := (gap v.two b₂ s w).stable v.positive
    (mul_le_mul_of_nonneg_right v.action (by linarith)) h s.1.action
  obtain ⟨p,hp,t,c⟩ := q.get a _ s.1.action k
  have ne : short L a B ≠ ⊤ := by
    intro f
    have y := widen L a (basic v.two b₂)
    rw [f] at y
    unfold Low at w
    rw [top_unique y,finrank_top] at w
    omega
  have t₀ : ∀ x ∈ L, x ∉ short L a B → 2 ≤ a x := by
    intro x hx x0
    exact b₂.trans (le_of_not_ge (fun t => x0 (member hx t)))
  obtain ⟨t',u⟩ := choose_scale h ne t₀
  exact ⟨_,.move w u ⟨hp,t,c.mono v.bound⟩⟩

end WilliamsSSE.Paper.Forms
end
