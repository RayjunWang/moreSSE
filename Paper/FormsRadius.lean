import Paper.FormsPath

/-! # A single bound for an exact transition between two input bases -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Forms
open Module WilliamsSSE.Lattice
variable {V ι : Type} [AddCommGroup V] [Module ℚ V]
  {L : AddSubgroup V} {T : ι → Endo V} {a : Gauge V}
  {C B R : ℚ} {H n : ℕ} {b : Basis (Fin n) ℚ V} {i : Fin n}
  {v w : V}
variable {d e : Basis (Fin n) ℚ V} {A U : Matrix (Fin n) (Fin n) ℤ}
  {F G : Endo V}
open Matrix
variable {N K : ℕ} {c : Gauge V}

def height (n M B : ℕ) := ((8*M)^2)^n * B
def sizeCap (n M B : ℕ) := M + (n+1)*height n M B
def transition (n M B : ℕ) := cap n (sizeCap n M B)

theorem height_eq (n M B : ℕ) : (height n M B:ℚ) = radius M B n := by
  simp [height,radius]

theorem large (n K H : ℕ) : K ≤ sizeCap n K H := Nat.le_add_right _ _
theorem room (n K H : ℕ) : n*height n K H ≤ sizeCap n K H := by
  rw [sizeCap,Nat.succ_mul]
  omega

theorem input (k : 2 ≤ (K:ℚ)) (h : 2 ≤ (H:ℚ)) (n : ℕ) :
    H ≤ sizeCap n K H := by
  have g : H ≤ height n K H := by
    have e := base_le k h n
    rw [← height_eq] at e
    exact_mod_cast e
  exact g.trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos n)).trans (Nat.le_add_left _ _))

theorem short_of_basis (x : SmallBasis L a B b) : short L a B = ⊤ := by
  apply top_unique
  rw [← b.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact member (x.belongs i) (x.small i)

theorem expand (p : B ≤ C) (x : SmallBasis L a B b) : SmallBasis L a C b :=
  ⟨x.belongs,fun i => (x.small i).trans p⟩

theorem exact_transition [FiniteDimensional ℚ V] (h : Model L T)
    (s : Splits T C R) (v : Threshold V C R K)
    (t : 2 ≤ (H:ℚ)) (r : Regular L T C a) (q : Regular L T C c)
    (x : chosen L H a b) (y : chosen L H c d) :
    Walk (transition n K H) (tuple T b) (tuple T d) (table b d 1) (table d b 1) := by
  have e : finrank ℚ V = n := (finrank_eq_card_basis b).trans (Fintype.card_fin n)
  have g : Path (Short L T C (radius K H (finrank ℚ V))) (Gauge.Near 2) a c :=
    connect h s v t ⟨r,short_of_basis x.2⟩ ⟨q,short_of_basis y.2⟩
  rw [e,← height_eq] at g
  have u : (K:ℚ) ≤ sizeCap n K H := by exact_mod_cast large n K H
  have l : (H:ℚ) ≤ sizeCap n K H := by exact_mod_cast input v.two t n
  exact along e h (v.action.trans u) (v.two.trans u) (room n K H) g
    ⟨x.1,expand l x.2⟩ ⟨y.1,expand l y.2⟩

theorem representative [FiniteDimensional ℚ V] (e : finrank ℚ V = n)
    (h : Model L T) (s : Splits T C R) (v : Threshold V C R K) (r : Regular L T C a) :
    ∃ d : Basis (Fin n) ℚ V, Integral L d ∧ Vertex (transition n K 2) (tuple T d) := by
  obtain ⟨c,t⟩ := reduce h s v r
  have hh := height_eq n K 2
  norm_num only [Nat.cast_ofNat] at hh
  rw [e,← hh] at t
  obtain ⟨d,x,y⟩ := choose e h t (room n K 2)
  exact ⟨d,x,tuple_bound h t.1 (v.action.trans (by exact_mod_cast large n K 2)) x y⟩

end WilliamsSSE.Paper.Forms
end
