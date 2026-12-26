import Paper.RegisterTriangular
import Paper.StairWord
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Horizontal concatenation with addressable columns -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
variable {d m k r : X → ℕ}
open Matrix Minors MinorWeights
variable {A : ∀ x, Matrix (Fin (n x)) (Fin (m x)) ℤ} {c : X → ℕ}
  {u : ∀ x, Fin (n x) → Fin (m x)}

section
variable {r m n : ℕ} (L : Matrix (Fin r) (Fin m) ℤ) (R : Matrix (Fin r) (Fin n) ℤ)

def joinCols : Matrix (Fin r) (Fin (m+n)) ℤ :=
  Matrix.of fun i j => Sum.elim (L i) (R i) (finSumFinEquiv.symm j)

theorem join_left (i : Fin r) (j : Fin m) :
    joinCols L R i (Fin.castAdd n j)=L i j := by simp [joinCols]

theorem join_right (i : Fin r) (j : Fin n) :
    joinCols L R i (Fin.natAdd m j)=R i j := by simp [joinCols]

end

theorem Entries.join {B : ∀ x, Matrix (Fin (n x)) (Fin (k x)) ℤ}
    (h : Entries Γ A) (t : Entries Γ B) (q : Can Γ m) :
    Entries Γ (fun x => joinCols (A x) (B x)) := by
  intro Y Δ v i j r s
  let w (y : Y) := (j y).val < m (v y)
  apply Signed.branch (s.can.lt (q.pull v))
  · let o := Query.incl Δ w
    let k (z : {y // w y}) : Fin (m (v (o z))) := ⟨(j z).val,z.property⟩
    refine (h (v.comp o) (j:=k) (r.pull o) (s.can.pull o)).congr ?_
    intro z
    exact (join_left (A _) (B _) (i z) (k z)).symm.trans
      (congrArg (joinCols (A (v z)) (B (v z)) (i z)) (Fin.ext rfl))
  · let o := Query.incl Δ fun y => ¬ w y
    have u (z : {y // ¬w y}) : m (v z) ≤ (j z).val := le_of_not_gt z.property
    let k₀ (z : {y // ¬ w y}) : Fin (k (v (o z))) :=
      ⟨(j z).val-m (v z),by change _ < k (v z);have : (j z).val < m (v z) + k (v z) := (j z).isLt;have := u z;omega⟩
    refine (t (v.comp o) (j:=k₀) (r.pull o) ((s.can.sub (q.pull v)).pull o)).congr ?_
    intro z
    exact (join_right (A _) (B _) (i z) (k₀ z)).symm.trans
      (congrArg (joinCols (A (v z)) (B (v z)) (i z)) (Fin.ext (Nat.add_sub_of_le (u z))))

end WilliamsSSE.Paper.Machine
end
