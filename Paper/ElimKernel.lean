import Paper.ElimBounds

/-! # The kernel has a short integral spanning family -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Elimination
open WilliamsSSE.Lattice Module Matrix
open WilliamsSSE.Linear (Height)
variable {V I : Type} [AddCommGroup V] [Module ℚ V] [Fintype I] {L : AddSubgroup V}
  {a : Gauge V} {F : I → Dual ℚ V} {n h m u d k j r H t w : ℕ}
  {b : Basis (Fin n) ℚ V} {X : Matrix I (Fin n) ℤ} {Y : Matrix (Fin n) I ℤ}
  {W : Submodule ℚ V}

def cost (n r m h d t : ℕ) := d*h+size n r h t (m*h)

theorem kernel (p : SmallBasis L a (h:ℚ) b) (f : Equations L a m F)
    (c : ∀ z, z ∈ W ↔ ∀ i, F i z=0) (e : X*Y*X=d • X)
    (g : ∀ i j, F i (b j)=(X i j:ℚ)) (r : Height Y t) (q : 0<d) :
    Built L a (cost n (Fintype.card I) m h d t) W := by
  let H := short (L ⊓ W.toAddSubgroup) a (cost n (Fintype.card I) m h d t)
  let T : V →ₗ[ℚ] V := d • LinearMap.id-sectionMap F b Y
  have eq (x : V) : T x=d • x-sectionMap F b Y x := rfl
  have j (i : Fin n) : T (b i) ∈ H := by
    rw [eq]
    refine member ⟨L.sub_mem (L.nsmul_mem (p.belongs i) d) (section_integral p f (p.belongs i)),
      (c _).mpr ?_⟩ ?_
    · intro u
      rw [map_sub,map_nsmul,section_eq e g,sub_self]
    have s : ∀ j, |F j (b i)| ≤ ((m*h:ℕ):ℚ) :=
      fun j => (f.bound j _).trans (by rw [Nat.cast_mul];gcongr;exact p.small _)
    refine (a.sub _ _).trans (le_trans (add_le_add ?_ (section_size p r s))
      (show ((d*h:ℕ):ℚ)+_ ≤ _ by rw [cost,Nat.cast_add]))
    rw [← Nat.cast_smul_eq_nsmul ℚ,a.scale,abs_of_nonneg (Nat.cast_nonneg _),Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (p.small i) (by positivity)
  intro x h
  have z : T x ∈ H := by
    rw [← b.sum_repr x,map_sum]
    exact H.sum_mem fun i _ => by rw [map_smul];exact H.smul_mem _ (j i)
  rw [eq,section_zero x ((c x).mp h),sub_zero,← Nat.cast_smul_eq_nsmul ℚ] at z
  have nz : (d:ℚ)≠0 := by positivity
  simpa only [inv_smul_smul₀ nz] using H.smul_mem (d:ℚ)⁻¹ z

end WilliamsSSE.Paper.Elimination
end
