import Paper.FormsTable

/-! # Explicit entry bounds for action tuples and edges -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Forms
open Module WilliamsSSE.Lattice
variable {V ι : Type} [AddCommGroup V] [Module ℚ V]
  {L : AddSubgroup V} {T : ι → Endo V} {a : Gauge V}
  {C B : ℚ} {H n : ℕ} {b : Basis (Fin n) ℚ V} {i : Fin n}
  {v w : V}
variable {d e : Basis (Fin n) ℚ V} {A U : Matrix (Fin n) (Fin n) ℤ}
  {F G : Endo V}
open Matrix

variable {N : ℕ} {c : Gauge V}

def Within (N : ℕ) (A : Square n) := ∀ i j, |A i j| ≤ (N:ℤ)
def cap (n N : ℕ) := 2*(Lattice.gap n N)^n * (N*N)

theorem table_bound (z : Regular L T C a)
    (x : Integral L b) (y : Integral L d) (s : SmallBasis L a N b)
    (p : Keeps L F) (l : ∀ i, a (F (d i)) ≤ (N:ℚ)*N) :
    Within (cap n N) (table b d F) := by
  intro i j
  have u := coordinate (scale_grid n N) s z (F (d j)) i
  rw [Fintype.card_fin] at u
  have t := u.trans (mul_le_mul_of_nonneg_left (l j) (by positivity))
  have w := congrFun (congrFun (represents x y p) i) j
  rw [rational_apply,LinearMap.toMatrix_apply] at w
  rw [← w] at t
  unfold cap
  exact_mod_cast t

theorem tuple_bound (h : Model L T) (z : Regular L T C a) (c : C ≤ N)
    (x : Integral L b) (s : SmallBasis L a N b) (i : ι) :
    Within (cap n N) (tuple T b i) := by
  refine table_bound z x x s (h.integral i) (fun j => ?_)
  exact (z.action i _).trans (mul_le_mul c (s.small _) (a.nonneg _) (by positivity))

theorem edge_bound (z : Regular L T C a) (p : 2 ≤ (N:ℚ)) (e : Gauge.Near 2 a c)
    (x : Integral L b) (y : Integral L d) (s : SmallBasis L a N b) (t : SmallBasis L c N d) :
    Within (cap n N) (table b d 1) :=
  table_bound z x y s (identity _) fun j =>
    ((e _).1.trans (mul_le_mul p (t.small j) (c.nonneg _) (by positivity)) :
      a (d j) ≤ (N:ℚ)*N)

def chosen (L : AddSubgroup V) (N : ℕ) (a : Gauge V) (b : Basis (Fin n) ℚ V) :=
  Integral L b ∧ SmallBasis L a N b

theorem choose [FiniteDimensional ℚ V] (q : finrank ℚ V = n) (h : Model L T)
    (w : Short L T C (H:ℚ) a) (p : n*H ≤ N) :
    ∃ b : Basis (Fin n) ℚ V, chosen L N a b := by
  obtain ⟨b,s⟩ := choose_basis q w.2
  obtain ⟨d,x,y⟩ := basis (scale_grid n H) s w.1 h
  exact ⟨d,x,y.belongs,fun i => (y.small i).trans (by exact_mod_cast p)⟩

end WilliamsSSE.Paper.Forms
end
