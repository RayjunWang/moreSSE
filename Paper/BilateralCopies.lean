import Paper.BilateralMatrix

/-!
# Out-splitting according to the next label

Only copies with at least one eligible follower are included.
The old graph may also have vertices with no allowed successors.
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy
open scoped Classical
variable {G H K : Graph} {m n a b : ℕ}

variable {L : Type} [Fintype L]

def split (G : Graph) (f : G.V → L) : Graph where
  V := {a : G.V × L // ∃ v, G.edge a.1 v ∧ f v = a.2}
  edge a b := G.edge a.val.1 b.val.1 ∧ f b.val.1 = a.val.2

theorem split_step (G : Graph) (f : G.V → L) :
    Williams.Subdivision.SSE G.M (split G f).M := by
  let R := Matrix.of fun (x : G.V) (p : (split G f).V) => mark (x = p.val.1)
  let S := Matrix.of fun (p : (split G f).V) (x : G.V) =>
    mark (G.edge p.val.1 x ∧ f x = p.val.2)
  apply Williams.Subdivision.pair_of R S
  · ext i j
    apply count_one (G.edge i j) (fun p : (split G f).V => i = p.val.1)
      (fun p => G.edge p.val.1 j ∧ f j = p.val.2)
    · constructor
      · exact fun h => ⟨⟨(i,f j),j,h,rfl⟩,rfl,h,rfl⟩
      · rintro ⟨p,rfl,h,_⟩
        exact h
    · intro p q h a k b
      exact Subtype.ext (Prod.ext (h.symm.trans k) (a.2.symm.trans b.2))
  · ext p q
    apply count_one ((split G f).edge p q)
      (fun x => G.edge p.val.1 x ∧ f x = p.val.2) (fun x => x = q.val.1)
    · constructor
      · exact fun e => ⟨q.val.1,e,rfl⟩
      · rintro ⟨x,e,rfl⟩
        exact e
    · exact fun _ _ _ r _ s => r.trans s.symm

end WilliamsSSE.Paper.Conjugacy
end
