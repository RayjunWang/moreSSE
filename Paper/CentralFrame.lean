import Paper.CentralDetect

/-! # Witnesses for all residue signatures -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat)
open Second Matrix Finset
open scoped Fin.CommRing Fin.NatCast
variable {n d m p k l : ℕ} {b : Bool} {A : Mat n n}
  {X Y : Matrix (Fin n) (Fin n) ℤ} {R : Type} [CommRing R]
variable {G L T : Type} [Group G] [AddCommGroup L] [AddCommGroup T]
  {f : G →* Multiplicative L} {χ : G →* Multiplicative T}

theorem frames (u : Test G) (v : Fin d → Test G) (g : Fin d → G)
    (off : ∀ i, u (g i) = 1)
    (unit : ∀ i j, (v i (g j)).toAdd = if j=i then (1:Bit) else 0)
    (z : Fin d → Bit) : ∃ x, u x=1 ∧ ∀ i, (v i x).toAdd=z i := by
  let f (i : Fin d) := (g i)^(z i).val
  have h (k : Test G) : (k (List.ofFn f).prod).toAdd =
      ∑ i, (z i).val • (k (g i)).toAdd := by
    rw [map_list_prod,List.map_ofFn,← List.sum_ofFn]
    have conv (s : List (Multiplicative Bit)) : s.prod.toAdd=(s.map Multiplicative.toAdd).sum := by
      induction s with
      | nil => rfl
      | cons x s ih => rw [List.prod_cons,addTwo,ih,List.map_cons,List.sum_cons]
    rw [conv,List.map_ofFn]
    congr 2
    funext j
    simp only [Function.comp_apply,f,map_pow]
    rfl
  refine ⟨(List.ofFn f).prod,Multiplicative.toAdd.injective ?_,?_⟩
  · rw [h u]
    simp [off]
  intro i
  rw [h (v i),sum_eq_single i]
  · rw [unit,if_pos rfl,nsmul_eq_mul,mul_one]
    exact Fin.cast_val_eq_self _
  · intro j _ w
    rw [unit,if_neg w,smul_zero]
  simp

end WilliamsSSE.Paper.Central
end
