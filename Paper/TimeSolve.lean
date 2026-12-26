import Paper.TimeCharge
import Paper.TimeBoundedColumns

/-! # Evaluating joins and exact coordinates in polynomial time -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Stair
variable {m k : X → ℕ} {A : ∀ x, Pivot.Z (n x) (m x)} {B : ∀ x, Pivot.Z (n x) (k x)}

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


theorem Entries.transpose (p : Entries Γ A) : Entries Γ fun x => (A x)ᵀ := by
  intro Y Δ v i j r s
  exact p v s r

theorem Entries.solve (p : Entries Γ A) (q : Entries Γ B) (t : Brief Γ n) (u : Brief Γ m) :
    Entries Γ fun x => Stair.solve (A x) (B x) :=
  let h := p.pivot t u
  (h.1.mul q t).divide h.2

theorem Brief.branch {S : X → Prop} (p : Test Γ S)
    (h : Brief (Γ.sub S) fun x => f x)
    (g : Brief (Γ.sub (fun x => ¬ S x)) fun x => f x) : Brief Γ f := by
  refine ⟨p.branch h.can g.can,?_⟩
  obtain ⟨P,r⟩ := h.short
  obtain ⟨Q,s⟩ := g.short
  refine ⟨P+Q,fun x => ?_⟩
  rw [eval_add]
  by_cases u : S x
  · exact (r ⟨x,u⟩).trans (Nat.le_add_right ..)
  exact (s ⟨x,u⟩).trans (Nat.le_add_left ..)

end WilliamsSSE.Paper.Fast
end
