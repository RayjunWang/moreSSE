import Paper.PrivateZero

/-! # The two retained products are restrictions before any reduction modulo powers -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Subdivision
open Williams Williams.Restriction Williams.Restriction.Windows Williams.Restriction.Chains
open scoped Classical

variable {V E : Type} {n K d i j : ℕ}

variable {G : Weighted V E} {p : E → Prop} {A : Names G n}
  {D U F W : List ℕ} {R : Type} [CommRing R]

theorem jump_kept (B : Table R) (D U W : List ℕ)
    (h : ∀ i ∈ U, ∀ j ∈ U, ∀ k ∈ D, B i k * B k j = 0) :
    Agree (jump B (D ++ W)) (jump B W) U := by
  intro i hi j hj
  have z : (D.map fun k => B i k * B k j).sum = 0 := by
    have eqn : D.map (fun k => B i k * B k j) = D.map (fun _ => (0 : R)) :=
      List.map_congr_left (h i hi j hj)
    rw [eqn]
    simp
  rw [jump,jump,List.map_append,List.sum_append,z,zero_add]

theorem restrict_both (hK : 2 ≤ K) (a : Parts G p K A.left D U)
    (b : Parts G p K A.right F W) (t : R) :
    Agree (jump ((A.graph p).matrix t) (F ++ W)) (jump ((A.graph p).matrix t) W) U ∧
    Agree (jump ((A.graph p).matrix t) (D ++ U)) (jump ((A.graph p).matrix t) U) W := by
  constructor
  · apply jump_kept
    intro i hi j hj k hk
    obtain ⟨x,hx,rfl⟩ := (a.kept _).mp hi
    obtain ⟨y,hy,rfl⟩ := (a.kept _).mp hj
    obtain ⟨z,hz,rfl,h⟩ := b.omitted hk
    rw [Network.matrix,Network.matrix,A.out,A.back]
    by_cases e : G.front z = x
    · have w : G.rear z ≠ y := by
        intro f
        apply h
        exact hz.both hK (e.symm ▸ hx) (f.symm ▸ hy)
      simp [w]
    simp [e]
  apply jump_kept
  intro i hi j _ k hk
  obtain ⟨x,hx,rfl⟩ := (b.kept _).mp hi
  obtain ⟨z,_,rfl,h⟩ := a.omitted hk
  have e : G.rear x ≠ z := fun y => h (y ▸ hx.rear)
  rw [Network.matrix,A.back]
  simp [e]

end WilliamsSSE.Paper.Subdivision
end
