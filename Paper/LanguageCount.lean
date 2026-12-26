import Paper.LanguagePrefix

/-! # The number of nonempty edge strings is the sum of the matrix entries -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Words.Language
open Matrix Finset Filter
variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℕ} {i j : I}
  {n : ℕ}

theorem atVertex_power (A : Matrix I I ℕ) (n : ℕ) (i : I) :
    (atVertex A n i).card = ∑ j, (A ^ n) i j := by
  induction n generalizing i with
  | zero => simp [atVertex,Matrix.one_apply]
  | succ n ih =>
    rw [atVertex_card,pow_succ']
    simp only [ih,Matrix.mul_apply,Finset.mul_sum]
    exact sum_comm

def strings (A : Matrix I I ℕ) (n : ℕ) := univ.biUnion (atVertex A n)

theorem strings_card (A : Matrix I I ℕ) (n : ℕ) :
    (strings A (n+1)).card = mass (A^(n+1)) := by
  rw [strings,card_biUnion]
  · simp only [atVertex_power,mass]
  intro i _ j _ ne
  apply disjoint_left.mpr
  intro w v u
  obtain ⟨e,s,_,rfl⟩ := atVertex_succ.mp v
  obtain ⟨b,t,_,p⟩ := atVertex_succ.mp u
  exact ne (congrArg Sigma.fst (List.cons.inj p).1.symm)

end WilliamsSSE.Paper.Words.Language
end
