import Paper.LabelRead

/-! # Exact convolution on finite coefficient tables -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast.Materialize
open Williams WilliamsSSE.Bridge Polynomial Finset
open WilliamsSSE.Paper.Factorial
variable {U V : Type} {Γ : View U} {Δ : View V}
variable {n d b a i : U → ℕ} {F G : U → Z}

theorem Through.mul (p : Through Γ d F) (q : Through Γ d G) (t : Brief Γ d) :
    Through Γ d (fun x => F x * G x) := by
  intro V Δ v j h e
  have b : Brief Δ j := ⟨h,(t.pull v).short.mono e⟩
  refine (StreamZ.sum (u:=fun y l => (F (v y)).coeff l * (G (v y)).coeff (j y-l))
    (b.add (.lit 1)) ?_).congr ?_
  · intro W Θ w l c a
    exact (p (v.comp w) c (fun z => (Nat.le_of_lt_succ (a z)).trans (e _))).mul
      (q (v.comp w) ((h.pull w).sub c) (fun z => (Nat.sub_le ..).trans (e _)))
  intro y
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

end WilliamsSSE.Paper.Fast.Materialize
end
