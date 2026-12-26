import Paper.ElimKernel

/-! # A bounded integral point in a prescribed nonempty fibre -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Elimination
open WilliamsSSE.Lattice Module Matrix
open WilliamsSSE.Linear (Height)
variable {V I : Type} [AddCommGroup V] [Module ℚ V] [Fintype I] {L : AddSubgroup V}
  {a : Gauge V} {F : I → Dual ℚ V} {n h m u d k j r H t w : ℕ}
  {b : Basis (Fin n) ℚ V} {X : Matrix I (Fin n) ℤ} {Y : Matrix (Fin n) I ℤ}
  {W : Submodule ℚ V}

variable [FiniteDimensional ℚ V]

theorem fibre (p : SmallBasis L a (h:ℚ) b)
    (c : ∀ z, z ∈ W ↔ ∀ i, F i z=0) (e : X*Y*X=d • X)
    (g : ∀ i j, F i (b j)=(X i j:ℚ)) (r : Height Y t) (q : 0<d)
    (z : Built L a H W) {x : V} (l : x ∈ L) (s : ∀ i, |F i x|≤(w:ℚ)) :
    ∃ y ∈ L, x-y ∈ W ∧ a y ≤ ((n*H+size n (Fintype.card I) h t w:ℕ):ℚ) := by
  let v := (d:ℚ)⁻¹ • sectionMap F b Y x
  have nz : (d:ℚ)≠0 := by positivity
  have j : x-v ∈ W := by
    apply (c _).mpr;intro i
    rw [map_sub,map_smul,section_eq e g,← Nat.cast_smul_eq_nsmul ℚ,inv_smul_smul₀ nz,sub_self]
  obtain ⟨u,k,_,v₀⟩ := rounding (Nat.cast_nonneg _) (z j)
  refine ⟨x-u,L.sub_mem l k.1,by rw [sub_sub_cancel];exact k.2,?_⟩
  have v₁ : a v ≤ a (sectionMap F b Y x) := by
    unfold v
    rw [a.scale,abs_of_nonneg (by positivity : 0≤(d:ℚ)⁻¹)]
    exact mul_le_of_le_one_left (a.nonneg _) (inv_le_one_of_one_le₀ (by exact_mod_cast q))
  rw [finrank_eq_card_basis b,Fintype.card_fin] at v₀
  have v₂ : a (x-u) ≤ a (x-v-u) + a v := by
    simpa only [sub_add_cancel,sub_right_comm x v u] using a.triangle (x-v-u) v
  rw [Nat.cast_add,Nat.cast_mul]
  exact v₂.trans (add_le_add v₀ (v₁.trans (section_size p r s)))

end WilliamsSSE.Paper.Elimination
end
