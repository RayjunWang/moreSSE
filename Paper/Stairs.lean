import Paper.Diagonal

/-! # Intermediate lattices and their independently computed bases -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Stairs
open Matrix Minors
variable {r i l : ℕ}
abbrev M (r : ℕ) := Matrix (Fin r) (Fin r) ℤ
abbrev V (r : ℕ) := Fin r → ℤ
abbrev Index (r : ℕ) := Fin r ⊕ Fin r ⊕ Fin r

def lattice (T U : M r) (i : ℕ) (x : V r) :=
  ∃ a b, U *ᵥ a + T^i *ᵥ b = x

def frame (T U : M r) (i : ℕ) (C : M r) :=
  C.det ≠ 0 ∧ ∀ x, lattice T U i x ↔ generated C x

def enlarged (T U : M r) (i : ℕ) : Matrix (Fin r) (Index r) ℤ :=
  Matrix.of fun j => Sum.elim (U j) (Sum.elim ((T^i) j)
    (((↑((T^i).det.natAbs):ℤ) • (1 : M r)) j))

theorem scalar (T U : M r) (i : ℕ) :
    HasScalar (enlarged T U i) (fun j => .inr (.inr j)) (T.det.natAbs^i) := by
  intro j k
  change (((↑((T^i).det.natAbs):ℤ) • (1 : M r)) j k) = _
  rw [det_pow,Int.natAbs_pow,Matrix.smul_apply,smul_eq_mul,one_apply]
  split <;> simp

theorem expand (T U : M r) (i : ℕ) (a : Index r → ℤ) :
    enlarged T U i *ᵥ a =
      U *ᵥ (fun j => a (.inl j)) +
      (T^i *ᵥ (fun j => a (.inr (.inl j))) +
      ((↑((T^i).det.natAbs):ℤ) • (1 : M r)) *ᵥ (fun j => a (.inr (.inr j)))) := by
  funext j
  simp only [mulVec,dotProduct,enlarged,Matrix.of_apply,Fintype.sum_sum_type,
    Sum.elim_inl,Sum.elim_inr,Pi.add_apply]

theorem absorb (T : M r) :
    T * (T.det.sign • T.adjugate) = (T.det.natAbs : ℤ) • (1 : M r) := by
  rw [Matrix.mul_smul,Matrix.mul_adjugate,smul_smul,Int.sign_mul_self]

theorem enlarged_iff (T U : M r) (i : ℕ) (x : V r) :
    generated (enlarged T U i) x ↔ lattice T U i x := by
  constructor
  · rintro ⟨a,rfl⟩
    rw [expand,← absorb,← mulVec_mulVec,← mulVec_add]
    exact ⟨_,_,rfl⟩
  · rintro ⟨a,b,rfl⟩
    refine ⟨Sum.elim a (Sum.elim b 0),?_⟩
    rw [expand]
    change U *ᵥ a + (T^i *ᵥ b + _ *ᵥ (0 : V r)) = _
    rw [mulVec_zero,add_zero]

variable {T U B R C : M r} {x : V r}

theorem intermediate (u : T.det ≠ 0) (U : M r) (i : ℕ) :
    ∃ v : ∀ j, Recipe (enlarged T U i) (gcds (enlarged T U i)) j,
      (∀ j, (v j).count ≤ Nat.clog 2 T.det.natAbs + 1) ∧
        frame T U i (triangular v) := by
  obtain ⟨v,a,b,_⟩ := build (scalar T U i) (Int.natAbs_ne_zero.mpr u)
  exact ⟨v,a,b.1,fun x => (enlarged_iff T U i x).symm.trans (b.2 x)⟩

theorem initial (T U : M r) : frame T U 0 1 := by
  refine ⟨by simp,fun x => ?_⟩
  exact iff_of_true ⟨0,x,by simp⟩ ⟨x,one_mulVec x⟩

theorem final (u : T.det ≠ 0) (v : U*R=T^l) : frame T U l U := by
  have w : U.det * R.det ≠ 0 := by rw [← det_mul,v,det_pow]; exact pow_ne_zero _ u
  refine ⟨left_ne_zero_of_mul w,fun x => ⟨?_,?_⟩⟩
  · rintro ⟨a,b,rfl⟩
    exact ⟨a+R *ᵥ b,by rw [mulVec_add,mulVec_mulVec,v]⟩
  · rintro ⟨a,rfl⟩
    exact ⟨a,0,by simp⟩

theorem down (h : lattice T U (i+1) x) : lattice T U i x := by
  obtain ⟨a,b,rfl⟩ := h
  exact ⟨a,T *ᵥ b,by rw [mulVec_mulVec,← pow_succ]⟩

theorem up (e : T*U=U*B) (h : lattice T U i x) : lattice T U (i+1) (T *ᵥ x) := by
  obtain ⟨a,b,rfl⟩ := h
  exact ⟨B *ᵥ a,b,by rw [mulVec_add,mulVec_mulVec,mulVec_mulVec,mulVec_mulVec,e,← pow_succ']⟩

theorem invariant (e : T*U=U*B) (h : lattice T U i x) : lattice T U i (T *ᵥ x) :=
  down (up e h)

end WilliamsSSE.Paper.Stairs
end
