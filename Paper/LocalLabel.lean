import Paper.LocalTables

/-! # Reading localization intrinsically on the two lattices -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Local
open Matrix Module WilliamsSSE.Lattice Forms
variable {ι : Type} {n K N H d δ k : ℕ}
  {X Y Z : Tuple ι n} {w : ι → ℤ} {A B : Forms.Square n}
variable {V : Type} [AddCommGroup V] [Module ℚ V]
  {L M J : AddSubgroup V} {T : ι → Endo V} {S : Endo V}
  {C R : ℚ} {a : Gauge V} {b c e : Basis (Fin n) ℚ V}

variable [Fintype ι]

theorem clock_eq (h : Timer T S w d) (u : Stable T L) (x : Integral L b) :
    clock w (tuple T b) = coords b b S := by
  rw [clock,value,h.action,coords,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,map_zsmul,tuple,represents x x (u i)]

omit [Fintype ι] in
theorem action (u : Stable T L) (v : Stable T M) (x : Integral L b) (y : Integral M c) :
    Arrow (tuple T b) (tuple T c) (swap b c) (swap c b) := by
  refine ⟨by rw [swap_swap,swap_self],by rw [swap_swap,swap_self],?_⟩
  intro i
  rw [tuple,tuple,on_grid x x (u i),on_grid y y (v i),swap,coords_mul,coords_mul,mul_one,one_mul]

theorem clock_power (q : Timer T S w d) (l : Stable T L) (x : Integral L b)
    (k : ℕ) (c : Basis (Fin n) ℚ V) :
    clock w (tuple T b)^k * swap b c = coords b c (S^k) := by
  rw [clock_eq q l x,coords_pow,swap,coords_mul,mul_one]

theorem clears_iff (q : Timer T S w d) (l : Stable T L) (x : Integral L b) (y : Integral M c) :
    Clears w (tuple T b) (swap b c) ↔ ∃ k : ℕ, Into (S^k) M L :=
  exists_congr fun k => by rw [clock_power q l x,into_iff x y]

end WilliamsSSE.Paper.Local
end
