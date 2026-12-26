import Paper.RegisterRatio

/-! # Summing ratios without needing a common input denominator -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
variable {I J K L : X → Type} {r s : X → ℤ}
  {U V : ∀ x, Matrix (I x) (J x) ℤ} {W : ∀ x, Matrix (J x) (K x) ℤ}
variable {q u t : X → ℚ}

theorem Ratio.sum {f : ∀ x, Fin (n x) → ℚ} (p : Short Γ n)
    (h : Ratio (positions Γ n) (fun z => f z.1 z.2)) :
    Ratio Γ (fun x => ∑ i, f x i) := by
  obtain ⟨d,i,j,c,k,l⟩ := h
  let D (x : X) := ∏ z : Fin (n x), d ⟨x,z⟩
  have r : Brief Γ D := Brief.prod (u:=fun x z => d ⟨x,z⟩) p i
  have s : Brief Γ (fun x => ∑ z : Fin (n x), D x/d ⟨x,z⟩ * c ⟨x,z⟩) :=
    Brief.sum p (((r.after (Sigma.fst : Positions n → X)).div i).mul k)
  have w (x) : D x ≠ 0 := Finset.prod_ne_zero_iff.mpr fun z _ => j ⟨x,z⟩
  refine ⟨_,r,w,_,s,fun x => ?_⟩
  rw [Finset.mul_sum,Int.cast_sum]
  apply Finset.sum_congr rfl
  intro z _
  have a : d ⟨x,z⟩ ∣ D x := Finset.dvd_prod_of_mem (fun y => d ⟨x,y⟩) (Finset.mem_univ z)
  rw [Int.cast_mul,← l ⟨x,z⟩,← mul_assoc,← Int.cast_mul,Int.ediv_mul_cancel a]

theorem Ratio.sumAny [∀ x, Fintype (I x)] {f : ∀ x, I x → ℚ}
    (p : Few Γ I)
    (h : ∀ {Y : Type} (v : Y → X) (i : ∀ y, I (v y)),
      Ratio (Γ.after v) (fun y => f (v y) (i y))) :
    Ratio Γ (fun x => ∑ i, f x i) := by
  let k (x : X) := (Fintype.equivFin (I x)).symm
  refine (Ratio.sum (f:=fun x j => f x (k x j)) p
    (h (Sigma.fst : Positions (fun x => Fintype.card (I x)) → X) (fun z => k z.1 z.2))).congr ?_
  exact fun x => Equiv.sum_comp (k x) (f x)

theorem Ratio.sumFin {f : ∀ x, Fin (n x) → ℚ} (p : Short Γ n)
    (h : ∀ {Y : Type} (v : Y → X) (i : ∀ y, Fin (n (v y))),
      Ratio (Γ.after v) (fun y => f (v y) (i y))) :
    Ratio Γ (fun x => ∑ i, f x i) :=
  .sum p (h (Sigma.fst : Positions n → X) Sigma.snd)

end WilliamsSSE.Paper.Machine
end
