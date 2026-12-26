import Paper.LocalPath

/-! # Order-stable lattices and a central time operator -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Local
open Matrix Module WilliamsSSE.Lattice Forms
variable {ι : Type} {n K N H d δ k : ℕ}
  {X Y Z : Tuple ι n} {w : ι → ℤ} {A B : Forms.Square n}
variable {V : Type} [AddCommGroup V] [Module ℚ V]
  {L M J : AddSubgroup V} {T : ι → Endo V} {S : Endo V}
  {C R : ℚ} {a : Gauge V} {b c e : Basis (Fin n) ℚ V}

def Stable (T : ι → Endo V) (L : AddSubgroup V) := ∀ i, Keeps L (T i)

def Contains (d : ℕ) (L M : AddSubgroup V) :=
  ∀ x ∈ L, (d:ℚ) • x ∈ M

structure Nice (L : AddSubgroup V) (T : ι → Endo V) (C : ℚ) : Prop where
  model : Model L T
  regular : ∃ a, Regular L T C a

theorem Nice.stable (h : Nice L T C) : Stable T L := h.model.integral

theorem set_span (l : 0 < d) (h : Contains d L M) :
    Submodule.span ℚ (L : Set V) ≤ Submodule.span ℚ (M : Set V) := by
  have p : (d:ℚ) ≠ 0 := by exact_mod_cast l.ne'
  apply Submodule.span_le.mpr
  intro x hx
  have e := (Submodule.span ℚ (M : Set V)).smul_mem (d:ℚ)⁻¹
    (Submodule.subset_span (h x hx))
  rwa [inv_smul_smul₀ p] at e

theorem restrict (u : M ≤ L) (r : Regular L T C a) : Regular M T C a :=
  ⟨fun _ h => r.minimum _ (u h),r.action⟩

theorem inherited (h : Nice L T C) (u : M ≤ L) (v : Stable T M)
    (l : 0 < d) (q : Contains d L M) : Nice M T C := by
  obtain ⟨a,r⟩ := h.regular
  have z := set_span l q
  rw [h.model.spans] at z
  exact ⟨⟨top_unique z,v⟩,⟨a,restrict u r⟩⟩

variable [Fintype ι]

structure Timer (T : ι → Endo V) (S : Endo V) (w : ι → ℤ) (d : ℕ) : Prop where
  pos : 0 < d
  action : S = ∑ i, w i • T i
  central : ∀ i x, S (T i x) = T i (S x)
  reset : ∃ l : ℕ, ∀ L, Stable T L → ∀ x ∈ L, ∃ y ∈ L, S y = ((d^l:ℕ):ℚ) • x

theorem Timer.keeps (q : Timer T S w d) (v : Stable T L) : Keeps L S := by
  intro x u
  rw [q.action,LinearMap.sum_apply]
  exact L.sum_mem fun i _ => L.zsmul_mem (v i x u) _

theorem Timer.power (q : Timer T S w d) (k : ℕ) (i : ι) (x : V) :
    (S^k) (T i x) = T i ((S^k) x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply,ih,q.central,Module.End.mul_apply]

end WilliamsSSE.Paper.Local
end
