import Paper.LabelInverse

/-! # Products of polynomial shears of order two -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast.Materialize
open Williams WilliamsSSE.Bridge Polynomial
open WilliamsSSE.Paper.Factorial
variable {U V : Type} {Γ : View U} {Δ : View V}
variable {n d b a i : U → ℕ} {F G : U → Z}
open Williams.Layer Symbols
open scoped Fin.CommRing
variable {N : ℕ} {v : ∀ x, SG.Vector (n x)}

def Two (Γ : View U) (d : U → ℕ) (M : U → M2) : Prop :=
  ∀ i j, Through Γ d (fun x => M x i j)

namespace Two

theorem mul {A B : U → M2} (p : Two Γ d A) (q : Two Γ d B) (h : Brief Γ d) :
    Two Γ d (fun x => A x * B x) := by
  intro i j
  refine (((p i 0).mul (q 0 j) h).add ((p i 1).mul (q 1 j) h)).congr fun x => ?_
  simp only [Matrix.mul_apply,Fin.sum_univ_two]

theorem shear (i j : Fin 2) (p : Through Γ d F) :
    Two Γ d (fun x => 1 + Matrix.single i j (F x)) := by
  intro l r
  simp only [Matrix.add_apply,Matrix.one_apply,Matrix.single_apply]
  split_ifs
  · exact Through.one.add p
  · exact Through.one.add Through.zero
  · exact Through.zero.add p
  · exact Through.zero.add Through.zero

theorem upper (p : Through Γ d F) : Two Γ d (fun x => east (F x)) :=
  shear _ _ p

theorem lower (p : Through Γ d F) : Two Γ d (fun x => south (F x)) :=
  shear _ _ p

end Two

end WilliamsSSE.Paper.Fast.Materialize
end
