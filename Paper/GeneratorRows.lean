import Paper.GeneratorThin

/-! # An executable algorithm imposing one row at a time -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Generators
open Finset Cone LinearSets
variable {I : Type} [Fintype I] {w : I → ℤ} {s : Finset (I → ℤ)}
  {S T V : Finset (I → ℕ)} {x y z u : I → ℕ} {n k : ℕ}
variable [DecidableEq I]

def axes (I : Type) [Fintype I] [DecidableEq I] : Finset (I → ℕ) :=
  univ.image fun i => fun j => if i = j then 1 else 0

theorem initial (I : Type) [Fintype I] [DecidableEq I] : Generates ∅ (axes I) := by
  refine ⟨?_,by simp [solves],?_⟩
  · intro x e
    obtain ⟨i,_,rfl⟩ := mem_image.mp e
    intro q
    have b := congrFun q i
    simp at b
  intro x _
  have v (i : I) : Span (axes I) (fun j => if i = j then 1 else 0) :=
    .gen (mem_image_of_mem _ (mem_univ i))
  have t := LinearSets.Span.sum univ _ (fun i _ => (v i).scale (x i))
  have b : (∑ i, x i • (fun j => if i = j then 1 else 0 : I → ℕ)) = x := by
    funext j
    simp [Finset.sum_apply,mul_ite]
  rwa [b] at t

def impose (w : I → ℤ) (S : Finset (I → ℕ)) := thin (zeros w (complete w S))

def generate : List (I → ℤ) → Finset (I → ℕ)
  | [] => axes I
  | w::L => impose w (generate L)

theorem generates (L : List (I → ℤ)) : Generates L.toFinset (generate L) := by
  induction L with
  | nil => exact initial _
  | cons w L ih =>
    rw [generate,List.toFinset_cons]
    exact (ih.add w).thin

end WilliamsSSE.Paper.Generators
end
