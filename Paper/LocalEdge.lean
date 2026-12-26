import Paper.LocalInclusion

/-! # Both inclusion labels fit a common bound -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Local
open Matrix Module WilliamsSSE.Lattice Forms
variable {ι : Type} {n K N H d δ k : ℕ}
  {X Y Z : Tuple ι n} {w : ι → ℤ} {A B : Forms.Square n}
variable {V : Type} [AddCommGroup V] [Module ℚ V]
  {L M J : AddSubgroup V} {T : ι → Endo V} {S : Endo V}
  {C R : ℚ} {a : Gauge V} {b c e : Basis (Fin n) ℚ V}

theorem span_scaled (l : 0 < d) (i : Contains d L M) (h : SmallBasis L a H b) :
    short M a ((d*H:ℕ):ℚ) = ⊤ := by
  have p : (d:ℚ) ≠ 0 := by exact_mod_cast l.ne'
  apply top_unique
  rw [← b.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  have v := member (i _ (h.belongs j)) (B:=((d*H:ℕ):ℚ)) (a:=a) (by
    rw [a.scale,abs_of_nonneg (Nat.cast_nonneg _),Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (h.small _) (Nat.cast_nonneg _))
  have y := (short M a ((d*H:ℕ):ℚ)).smul_mem (d:ℚ)⁻¹ v
  rwa [inv_smul_smul₀ p] at y

theorem forward_bound (r : Regular L T C a) (x : chosen L N a b) (y : chosen M N a c)
    (v : M ≤ L) (l : 1 ≤ N) : Within (cap n N) (Forms.table b c 1) := by
  refine table_bound r x.1 y.1 x.2 (into_sub v) (fun i => ?_)
  exact (y.2.small i).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast l))

theorem reverse_bound (r : Regular M T C a) (x : chosen L N a b) (y : chosen M N a c)
    (z : Contains d L M) (l : d ≤ N) : Within (cap n N) (back d b c) := by
  refine table_bound r y.1 x.1 y.2 (show Into ((d:ℚ) • 1) L M from z) (fun i => ?_)
  change a ((d:ℚ) • b i) ≤ _
  rw [a.scale,abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul (by exact_mod_cast l) (x.2.small _) (a.nonneg _) (by positivity)

theorem adjacent [Fintype ι] (p : Timer T S w d) (l : Model L T) (m : Model M T)
    (r : Regular L T C a) (x : chosen L N a b) (y : chosen M N a c)
    (v : M ≤ L) (z : Contains d L M) (h : Into S L M)
    (u : C ≤ N) (w' : d ≤ N) :
    Travel w d (cap n N) (tuple T b) (tuple T c) (swap b c) (swap c b) := by
  have g := restrict v r
  have e := tested p l.integral m.integral x.1 y.1 v z h
    (tuple_bound l r u x.1 x.2) (tuple_bound m g u y.1 y.2)
    (forward_bound r x y v (p.pos.trans_le w')) (reverse_bound g x y z w')
  have b' := travel le_rfl e
  rw [reverse x.1 y.1 z p.pos,on_grid x.1 y.1 (into_sub v)] at b'
  exact b'

end WilliamsSSE.Paper.Local
end
