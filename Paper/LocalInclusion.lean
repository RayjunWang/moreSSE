import Paper.LocalLabel

/-! # An inclusion is represented by one edge -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Local
open Matrix Module WilliamsSSE.Lattice Forms
variable {ι : Type} {n K N H d δ k : ℕ}
  {X Y Z : Tuple ι n} {w : ι → ℤ} {A B : Forms.Square n}
variable {V : Type} [AddCommGroup V] [Module ℚ V]
  {L M J : AddSubgroup V} {T : ι → Endo V} {S : Endo V}
  {C R : ℚ} {a : Gauge V} {b c e : Basis (Fin n) ℚ V}

def back (d : ℕ) (b c : Basis (Fin n) ℚ V) :=
  Forms.table c b ((d:ℚ) • 1)

theorem into_sub (u : M ≤ L) : Into (1:Endo V) M L := fun _ t => u t

theorem back_value (x : Integral L b) (y : Integral M c) (v : Contains d L M) :
    rational n (back d b c) = (d:ℚ) • swap c b := by
  rw [back,on_grid y x (show Into ((d:ℚ) • 1) L M from v),coords,map_smul]
  rfl

theorem reverse (x : Integral L b) (y : Integral M c) (v : Contains d L M) (l : 0 < d) :
    divide d (back d b c) = swap c b := by
  have p : (d:ℚ) ≠ 0 := by exact_mod_cast l.ne'
  rw [divide,back_value x y v,inv_smul_smul₀ p]

variable [Fintype ι]

theorem tested (p : Timer T S w d) (l : Stable T L) (m : Stable T M)
    (x : Integral L b) (y : Integral M c) (v : M ≤ L) (z : Contains d L M) (h : Into S L M)
    (r : Vertex N (tuple T b)) (s : Vertex N (tuple T c))
    (i : Within N (Forms.table b c 1)) (j : Within N (back d b c)) :
    Direct w d N d (tuple T b) (tuple T c) (Forms.table b c 1) (back d b c) := by
  have a : rational n (Forms.table b c 1) = swap b c := on_grid x y (into_sub v)
  have k := back_value x y z
  refine ⟨p.pos,.inr rfl,r,s,i,j,?_,?_,?_,?_⟩
  · apply faithful
    rw [map_mul,a,k,Matrix.mul_smul,swap_swap,swap_self,scaled,map_one]
  · apply faithful
    rw [map_mul,a,k,Matrix.smul_mul,swap_swap,swap_self,scaled,map_one]
  · intro l'
    apply faithful
    rw [map_mul,map_mul,a,(action l m x y).law]
  · refine ⟨Forms.table c b S,?_⟩
    apply faithful
    rw [map_mul,k,scaled,on_grid y x h]
    change ((d:ℚ) • swap c b) * clock w (tuple T b) = _
    rw [clock_eq p l x,Matrix.smul_mul,swap,coords_mul,one_mul]

end WilliamsSSE.Paper.Local
end
