import Paper.FormsMinimum

/-! # Triangular generators inside one fundamental parallelepiped -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Forms
open Module WilliamsSSE.Lattice
variable {V ι : Type} [AddCommGroup V] [Module ℚ V]
  {L : AddSubgroup V} {T : ι → Endo V} {a : Gauge V}
  {C B : ℚ} {H n : ℕ} {b : Basis (Fin n) ℚ V} {i : Fin n}
  {v w : V}

theorem Pivot.shorten (h : SmallBasis L a B b) (e : Pivot L b i v) :
    ∃ w, Pivot L b i w ∧ ∀ j, |b.repr w j| ≤ 1 := by
  let z (j : Fin n) := if j < i then ⌊b.repr v j⌋ else 0
  let u := v-integerPoint b z
  have k (j : Fin n) : b.repr u j = b.repr v j - (z j:ℚ) := by
    rw [show u = v-integerPoint b z from rfl,map_sub,Finsupp.sub_apply,coefficients]
  have y (j : Fin n) (t : i ≤ j) : b.repr u j = b.repr v j := by
    simp only [k,z,if_neg t.not_gt,Int.cast_zero,sub_zero]
  refine ⟨u,⟨⟨L.sub_mem e.1.1 (h.integer _),?_⟩,?_⟩,?_⟩
  · intro j r
    rw [y j (by omega),e.1.2 j r]
  · rw [y i le_rfl]
    exact e.2
  intro j
  rcases lt_trichotomy j i with t|rfl|r
  · simp only [k,z,if_pos t,abs_le]
    constructor <;> linarith [Int.floor_le (b.repr v j),Int.lt_floor_add_one (b.repr v j)]
  · rw [y j le_rfl,abs_of_pos e.2.1]
    exact e.2.2.1
  rw [y j r.le,e.1.2 j r,abs_zero]
  norm_num

theorem Pivot.subtract (h : Pivot L b i v) (t : Initial L b (i.val+1) w) (l : ℤ) :
    Initial L b (i.val+1) (w-l • v) := by
  refine ⟨L.sub_mem t.1 (L.zsmul_mem h.1.1 _),fun j e => ?_⟩
  rw [← Int.cast_smul_eq_zsmul ℚ,map_sub,map_smul,Finsupp.sub_apply,Finsupp.smul_apply,
    t.2 j e,h.1.2 j e,smul_zero,sub_zero]

theorem Pivot.remainder (h : Pivot L b i v) (t : Initial L b (i.val+1) w) :
    ∃ l : ℤ, Initial L b i.val (w-l • v) := by
  let l := ⌊b.repr w i/b.repr v i⌋
  have m := h.subtract t l
  refine ⟨l,m.1,?_⟩
  intro j e
  rcases e.eq_or_lt with z|z
  · have f : j = i := Fin.ext z.symm
    subst j
    have pos := h.2.1
    have b₁ : (l:ℚ) * b.repr v i ≤ b.repr w i :=
      (le_div_iff₀ pos).mp (Int.floor_le _)
    have b₂ : b.repr w i < ((l:ℚ)+1)*b.repr v i :=
      (div_lt_iff₀ pos).mp (Int.lt_floor_add_one _)
    have y : b.repr (w-l • v) i = b.repr w i-(l:ℚ)*b.repr v i := by
      rw [← Int.cast_smul_eq_zsmul ℚ,map_sub,map_smul,Finsupp.sub_apply,Finsupp.smul_apply,
        smul_eq_mul]
    by_contra ne
    have p := h.2.2.2 _ m (lt_of_le_of_ne (by linarith) (Ne.symm ne))
    linarith
  exact m.2 _ z

end WilliamsSSE.Paper.Forms
end
