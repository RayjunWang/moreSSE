import Paper.LocalRefine

/-! # Exact integer coordinates for maps between different lattices -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Local
open Matrix Module WilliamsSSE.Lattice Forms
variable {ι : Type} {n K N H d δ k : ℕ}
  {X Y Z : Tuple ι n} {w : ι → ℤ} {A B : Forms.Square n}
variable {V : Type} [AddCommGroup V] [Module ℚ V]
  {L M J : AddSubgroup V} {T : ι → Endo V} {S : Endo V}
  {C R : ℚ} {a : Gauge V} {b c e : Basis (Fin n) ℚ V}
variable {F G : Endo V}

def coords (b c : Basis (Fin n) ℚ V) (F : Endo V) : Mat n := LinearMap.toMatrix c b F
def swap (b c : Basis (Fin n) ℚ V) := coords b c 1

theorem entries (b c : Basis (Fin n) ℚ V) (F : Endo V) (i j : Fin n) :
    coords b c F i j = b.repr (F (c j)) i := LinearMap.toMatrix_apply ..

theorem coords_mul (b c e : Basis (Fin n) ℚ V) (F G : Endo V) :
    coords b c F * coords c e G = coords b e (F*G) :=
  (LinearMap.toMatrix_comp _ _ _ _ _).symm

theorem coords_pow (b : Basis (Fin n) ℚ V) (F : Endo V) (k : ℕ) :
    coords b b F ^ k = coords b b (F^k) :=
  (map_pow (LinearMap.toMatrixAlgEquiv b) F k).symm

theorem swap_self (b : Basis (Fin n) ℚ V) : swap b b = 1 := LinearMap.toMatrix_one b

theorem swap_swap (b c e : Basis (Fin n) ℚ V) : swap b c * swap c e = swap b e := by
  rw [swap,swap,swap,coords_mul,one_mul]

theorem on_grid (l : Integral L b) (m : Integral M c) (v : Into F M L) :
    rational n (table b c F) = coords b c F := by
  ext i j
  obtain ⟨z,p⟩ := l.2 _ (v _ (m.1 j)) i
  rw [rational_apply,Forms.table,of_apply,entries,p,Int.floor_intCast]

theorem point (l : Integral L b) {x : V} (v : ∀ i, ∃ z : ℤ, b.repr x i = z) : x ∈ L := by
  rw [← b.sum_repr x]
  apply L.sum_mem
  intro i _
  obtain ⟨k,w⟩ := v i
  rw [w,Int.cast_smul_eq_zsmul]
  exact L.zsmul_mem (l.1 i) _

theorem into_iff (l : Integral L b) (m : Integral M c) :
    Whole (coords b c F) ↔ Into F M L := by
  refine ⟨?_,fun v => ⟨_,on_grid l m v⟩⟩
  rintro ⟨A,w⟩ x h
  rw [← c.sum_repr x,map_sum]
  apply L.sum_mem
  intro j _
  obtain ⟨k,t⟩ := m.2 x h j
  rw [map_smul,t,Int.cast_smul_eq_zsmul]
  apply L.zsmul_mem
  apply point l
  exact fun i => ⟨A i j,by rw [← entries,← w,rational_apply]⟩

theorem table_bound (r : Regular L T C a)
    (l : Integral L b) (m : Integral M c) (s : SmallBasis L a N b)
    (p : Into F M L) (v : ∀ j, a (F (c j)) ≤ (N:ℚ)*N) :
    Within (cap n N) (table b c F) := by
  intro i j
  have g := coordinate (scale_grid n N) s r (F (c j)) i
  rw [Fintype.card_fin,← entries,← on_grid l m p,rational_apply] at g
  have t := g.trans (mul_le_mul_of_nonneg_left (v j) (by positivity))
  unfold cap
  exact_mod_cast t

end WilliamsSSE.Paper.Local
end
