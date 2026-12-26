import Paper.FormsTriangular
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! # A short integral basis without a bound on a common denominator -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Forms
open Module WilliamsSSE.Lattice
variable {V ι : Type} [AddCommGroup V] [Module ℚ V]
  {L : AddSubgroup V} {T : ι → Endo V} {a : Gauge V}
  {C B : ℚ} {H n : ℕ} {b : Basis (Fin n) ℚ V} {i : Fin n}
  {v w : V}

theorem generate {f : Fin n → V} (h : ∀ i, Pivot L b i (f i)) (P : AddSubgroup V)
    (e : ∀ i, f i ∈ P) : L ≤ P := by
  have s (j : ℕ) (u : j ≤ n) (x : V) (q : Initial L b j x) : x ∈ P := by
    induction j generalizing x with
    | zero =>
      have a : x = 0 := by
        apply b.repr.injective
        ext i
        rw [q.2 _ (Nat.zero_le _),map_zero,Finsupp.zero_apply]
      rw [a]
      exact P.zero_mem
    | succ j ih =>
      let i : Fin n := ⟨j,u⟩
      obtain ⟨l,t⟩ := (h i).remainder q
      exact (sub_add_cancel x (l • f i)) ▸ P.add_mem (ih (by omega) _ t) (P.zsmul_mem (e i) l)
  exact fun x a => s n le_rfl x ⟨a,fun i y => False.elim (by omega)⟩

def Integral (L : AddSubgroup V) (b : Basis (Fin n) ℚ V) :=
  (∀ i, b i ∈ L) ∧ ∀ x ∈ L, ∀ i, ∃ z : ℤ, b.repr x i = z

theorem integral_of_generators (e : ∀ j, b j ∈ L)
    (h : ∀ P : AddSubgroup V, (∀ j, b j ∈ P) → L ≤ P) : Integral L b := by
  refine ⟨e,fun x y i => ?_⟩
  let P : AddSubgroup V :=
    { carrier := {u | ∃ z : ℤ, b.repr u i = z}
      zero_mem' := ⟨0,by simp⟩
      add_mem' := by
        rintro v w ⟨u,a⟩ ⟨z,c⟩
        exact ⟨u+z,by simp [a,c]⟩
      neg_mem' := by
        rintro v ⟨u,a⟩
        exact ⟨-u,by simp [a]⟩ }
  refine h P (fun j => ?_) y
  exact ⟨if j=i then 1 else 0,by by_cases t : j=i <;> simp [t]⟩

theorem size (h : SmallBasis L a B b) (e : ∀ i, |b.repr v i| ≤ 1) :
    a v ≤ n*B := by
  calc
    a v = a (∑ i, b.repr v i • b i) := congrArg _ (b.sum_repr v).symm
    _ ≤ _ := a.sum _ _
    _ ≤ ∑ _i : Fin n, B := by
      apply Finset.sum_le_sum
      intro i _
      rw [a.scale]
      exact (mul_le_mul (e i) (h.small i) (a.nonneg _) (by norm_num)).trans (by simp)
    _ = _ := by simp

theorem basis (g : Grid (Fin n) B H) (h : SmallBasis L a B b)
    (r : Regular L T C a) (s : Model L T) :
    ∃ c : Basis (Fin n) ℚ V, Integral L c ∧ SmallBasis L a (n*B) c := by
  have ex (i : Fin n) : ∃ v, Pivot L b i v ∧ ∀ j, |b.repr v j| ≤ 1 := by
    obtain ⟨v,u⟩ := first g h r i
    exact u.shorten h
  choose f t k using ex
  have le : ⊤ ≤ Submodule.span ℚ (Set.range f) := by
    rw [← s.spans]
    exact Submodule.span_le.mpr (generate t _ (fun i => Submodule.subset_span ⟨i,rfl⟩) :
      L ≤ (Submodule.span ℚ (Set.range f)).toAddSubgroup)
  let c := basisOfTopLeSpanOfCardEqFinrank f le (finrank_eq_card_basis b).symm
  have ec : ⇑c = f := by simp [c]
  have hc : ∀ i, Pivot L b i (c i) := by rw [ec];exact t
  have d := fun i => (hc i).1.1
  exact ⟨c,integral_of_generators d (generate hc),d,by rw [ec];exact fun i => size h (k i)⟩

end WilliamsSSE.Paper.Forms
end
