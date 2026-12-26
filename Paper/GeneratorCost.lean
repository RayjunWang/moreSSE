import Paper.GeneratorSigns

/-! # Decreasing the coordinate sum and eliminating cancellation -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Generators
open Finset Cone LinearSets
variable {I : Type} [Fintype I] {w : I → ℤ} {s : Finset (I → ℤ)}
  {S T V : Finset (I → ℕ)} {x y z u : I → ℕ} {n k : ℕ}
variable {L B C : List (I → ℕ)}

def Exact (w : I → ℤ) (S : Finset (I → ℕ)) (z : I → ℕ) : Prop :=
  ∃ L, Uses S L ∧ L.sum = z ∧ cost w L = (value w z).natAbs

theorem add_volume (x y : I → ℕ) : volume (x+y) = volume x + volume y := by
  simp only [volume,Pi.add_apply,Finset.sum_add_distrib]

theorem smaller (p : y ≤ x) (q : y ≠ 0) : volume (x-y) < volume x := by
  have b : 0 < volume y := mass_pos q
  have t := add_volume (x-y) y
  rw [sub_plus p] at t
  omega

theorem split_cost (p : Covers w u z) :
    (value w u).natAbs + (value w (z-u)).natAbs = (value w z).natAbs := by
  have b := (covers_iff.mp p).2
  have h := add_value w (z-u) u
  rw [sub_plus p.le] at h
  omega

theorem cheapest (w : I → ℤ) (p : Span S z) :
    ∃ L, Uses S L ∧ L.sum = z ∧ ∀ B, Uses S B → B.sum = z → cost w L ≤ cost w B := by
  classical
  have h : ∃ k, ∃ L, Uses S L ∧ L.sum = z ∧ cost w L = k := by
    obtain ⟨L,e,g⟩ := span_list.mp p
    exact ⟨_,L,e,g,rfl⟩
  obtain ⟨L,e,g,a⟩ := Nat.find_spec h
  refine ⟨L,e,g,fun B y t => ?_⟩
  rw [a]
  exact Nat.find_min' h ⟨B,y,t,rfl⟩

end WilliamsSSE.Paper.Generators
end
