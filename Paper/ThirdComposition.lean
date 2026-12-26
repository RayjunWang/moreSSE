import Paper.ThirdProgram

/-! # Cost rules for sequential and parallel arithmetic computations -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LowPeriods.Arithmetic
open Williams.PositiveDelay Williams.StationaryTriangles WilliamsSSE.Signed
open Matrix Finset
variable {X I : Type} {Γ Δ Φ U V : Set (X → ℤ)} {a b c m n d : ℕ}
  {f g : X → ℤ}

theorem reuse (x : U ⊆ Γ) : Cost Γ 0 U := ⟨0,Γ,le_rfl,.empty,x⟩

theorem Cost.bound (p : Cost Γ a U) (h : a ≤ b) : Cost Γ b U := by
  obtain ⟨k,Δ,d,t,e⟩ := p
  exact ⟨k,Δ,d.trans h,t,e⟩

theorem Cost.out (p : Cost Γ a U) (h : V ⊆ U) : Cost Γ a V := by
  obtain ⟨k,Δ,d,t,e⟩ := p
  exact ⟨k,Δ,d,t,h.trans e⟩

theorem Cost.together (p : Cost Γ a U) (q : Cost Γ b V) : Cost Γ (a+b) (U ∪ V) := by
  obtain ⟨k,Δ,d,t,e⟩ := p
  obtain ⟨l,Φ,h,s,j⟩ := q
  obtain ⟨R,f,g,i⟩ := t.resume s t.keeps
  exact ⟨_,R,Nat.add_le_add d h,f,Set.union_subset (e.trans g) (j.trans i)⟩

theorem Cost.chain (p : Cost Γ a U) (q : Cost (Γ ∪ U) b V) : Cost Γ (a+b) V := by
  obtain ⟨k,Δ,d,t,e⟩ := p
  obtain ⟨l,Φ,h,s,j⟩ := q
  obtain ⟨W,y,_,v⟩ := t.resume s (Set.union_subset t.keeps e)
  exact ⟨_,W,Nat.add_le_add d h,y,j.trans v⟩

end WilliamsSSE.Paper.LowPeriods.Arithmetic
end
