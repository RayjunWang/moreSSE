import Paper.FormsObserve

/-! # Transporting the terminal basis along a specified integral intertwiner -/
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

theorem preserves (x : Integral L b) (A : Square n) :
    Keeps L (toLin b b (rational n A)) := by
  intro v hv
  rw [← b.sum_repr v,map_sum]
  apply L.sum_mem
  intro i _
  obtain ⟨k,g⟩ := x.2 v hv i
  rw [map_smul,g,Int.cast_smul_eq_zsmul,toLin_self]
  apply L.zsmul_mem
  apply L.sum_mem
  intro j _
  rw [rational_apply,Int.cast_smul_eq_zsmul]
  exact L.zsmul_mem (x.1 _) _

theorem integral_map (x : Integral L b) (f : V ≃ₗ[ℚ] V)
    (u : Keeps L f.toLinearMap) (v : Keeps L f.symm.toLinearMap) : Integral L (b.map f) := by
  exact ⟨fun i => u _ (x.1 i),fun y h i => x.2 _ (v y h) i⟩

theorem realize (x : Integral L b) (l : A*U=1) (r : U*A=1) :
    ∃ d : Basis (Fin n) ℚ V, Integral L d ∧ table b d 1 = A ∧ table d b 1 = U := by
  have p : rational n A * rational n U = 1 := by rw [← map_mul,l,map_one]
  have q : rational n U * rational n A = 1 := by rw [← map_mul,r,map_one]
  let f := Matrix.toLinOfInv b b p q
  let d := b.map f
  have z : Integral L d := integral_map x f (preserves x A) (preserves x U)
  have eq : table b d 1 = A := by
    apply faithful
    rw [represents x z (identity L)]
    ext i j
    rw [LinearMap.toMatrix_apply]
    change b.repr (toLin b b (rational n A) (b j)) i = _
    rw [← LinearMap.toMatrix_apply,LinearMap.toMatrix_toLin]
  refine ⟨d,z,eq,?_⟩
  calc
    table d b 1 = table d b 1 * (A*U) := by rw [l,mul_one]
    _ = U := by rw [← mul_assoc,← eq,inverse z x,one_mul]

theorem pull {Y : Tuple ι n} (h : Model L T) (x : Integral L b)
    (e : Arrow (tuple T b) Y A U) :
    ∃ d : Basis (Fin n) ℚ V, Integral L d ∧ table b d 1 = A ∧ table d b 1 = U ∧ tuple T d = Y := by
  obtain ⟨d,z,p,q⟩ := realize x e.left e.right
  refine ⟨d,z,p,q,funext fun i => ?_⟩
  have r := equation h x z i
  rw [p,e.law] at r
  have y := congrArg (U * ·) r
  rw [← mul_assoc,← mul_assoc,e.right,one_mul,one_mul] at y
  exact y.symm

end WilliamsSSE.Paper.Forms
end
