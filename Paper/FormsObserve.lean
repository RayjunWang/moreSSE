import Paper.FormsRadius

/-! # Uniform action cost from multiplication constants -/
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
variable [Fintype ι]

structure Rules (T : ι → Endo V) (C : ℚ) : Prop where
  positive : 0 ≤ C
  unit : ∃ i, T i = 1
  law : ∀ i j, ∃ w : ι → ℚ, (∑ k, |w k|) ≤ C ∧ T i * T j = ∑ k, w k • T k

def observe (b : Basis (Fin n) ℚ V) (T : ι → Endo V) (u : ι × Fin n) : Dual ℚ V :=
  (b.coord u.2).comp (T u.1)

theorem detects (t : Rules T C) (b : Basis (Fin n) ℚ V) : ∃ a, Peak a (observe b T) := by
  apply peak
  intro x h
  obtain ⟨i,e⟩ := t.unit
  apply b.repr.injective
  ext j
  have y : b.repr (T i x) j = 0 := h (i,j)
  simpa [e] using y

theorem observes (t : Rules T C) (p : Peak a (observe b T)) : Controls a T C := by
  intro j x
  refine p.le (mul_nonneg t.positive (a.nonneg x)) ?_
  rintro ⟨i,l⟩
  obtain ⟨w,u,h⟩ := t.law i j
  change |(b.coord l) ((T i*T j) x)| ≤ _
  rw [h,LinearMap.sum_apply,map_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right u (a.nonneg x))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [LinearMap.smul_apply,map_smul,smul_eq_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (p.bound x (k,l)) (abs_nonneg _)

theorem controlled (h : Model L T) (t : Rules T C) (x : Integral L b)
    (p : Peak a (observe b T)) : Regular L T C a :=
  ⟨(p.regular (fun v y i => x.2 _ (h.integral i.1 v y) i.2)).minimum,observes t p⟩

theorem start (h : Model L T) (t : Rules T C) (x : Integral L b) (u : Vertex H (tuple T b)) :
    ∃ a, Regular L T C a ∧ chosen L H a b := by
  obtain ⟨a,p⟩ := detects t b
  refine ⟨a,controlled h t x p,x,x.1,fun j => p.le (by positivity) ?_⟩
  rintro ⟨i,l⟩
  have e := congrFun (congrFun (represents x x (show Keeps L (T i) from h.integral i)) l) j
  rw [rational_apply,LinearMap.toMatrix_apply] at e
  change |b.repr (T i (b j)) l| ≤ _
  rw [← e]
  exact_mod_cast u i l j

end WilliamsSSE.Paper.Forms
end
