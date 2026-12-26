import Paper.BilateralMatrix

/-!
# Deleting a vertex with no possible successor
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy
open scoped Classical
variable {G H K : Graph} {m n a b : ℕ}

def erase (G : Graph) (a : G.V) : Graph where
  V := {x : G.V // x ≠ a}
  edge x y := G.edge x.val y.val

theorem erase_step (a : G.V) (h : ¬ ∃ v, G.edge a v) :
    Williams.Subdivision.SSE G.M (erase G a).M := by
  let R := Matrix.of fun (x : G.V) (p : (erase G a).V) => mark (x = p.val)
  let S := Matrix.of fun (p : (erase G a).V) (x : G.V) => mark (G.edge p.val x)
  apply Williams.Subdivision.pair_of R S
  · ext i j
    apply count_one (G.edge i j) (fun p : (erase G a).V => i = p.val)
      (fun p => G.edge p.val j)
    · constructor
      · intro e
        have k : i ≠ a := by
          rintro rfl
          exact h ⟨j,e⟩
        exact ⟨⟨i,k⟩,rfl,e⟩
      · rintro ⟨p,rfl,e⟩
        exact e
    · exact fun _ _ b _ c _ => Subtype.ext (b.symm.trans c)
  · ext p q
    apply count_one ((erase G a).edge p q)
      (fun x => G.edge p.val x) (fun x => x = q.val)
    · constructor
      · exact fun e => ⟨q.val,e,rfl⟩
      · rintro ⟨x,e,rfl⟩
        exact e
    · exact fun _ _ _ r _ s => r.trans s.symm

theorem erase_small (a : G.V) : Fintype.card (erase G a).V < Fintype.card G.V :=
  Fintype.card_subtype_lt (p := fun x => x ≠ a) (x := a) (by simp)

end WilliamsSSE.Paper.Conjugacy
end
