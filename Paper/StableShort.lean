import Paper.ElimSimultaneous
import Paper.StableHeights

/-! # Short integral elements spanning the full filtered algebra -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.StableOrder
open Module WilliamsSSE.Order WilliamsSSE.Filtered Williams.PositiveDelay
variable {J Z : Type} [Fintype J] [DecidableEq J] [PartialOrder Z]
  {A : Matrix J J ℤ} {l : J → Z} {n m q k : ℕ}
open WilliamsSSE.Lattice
open WilliamsSSE.Linear (Height)
variable {a : Gauge (Matrix J J ℚ)} {u d v r H : ℕ}

def testsBits (s u : ℕ) := s+u+(s+u)+1+0+1

def orderBits (s u : ℕ) := Elimination.smallBits (s*s) (s*s+s*s) (testsBits s u) 0

theorem built_small (h : Peak a entry) (t : Height A (2^u)) (l : J → Z) :
    Built (embed A l).range.toAddSubgroup (Filtered.norm A l a)
      (2^orderBits (Fintype.card J) u) ⊤ := by
  classical
  let s := Fintype.card J
  have w := full h
  have p : short up.range.toAddSubgroup a (1:ℕ) = ⊤ :=
    top_unique (w.trans (Submodule.span_mono fun _ v => ⟨v.1.1,v.2⟩))
  obtain ⟨b,g⟩ := choose_basis (Filtered.rank J) p
  have v := (Forms.count s).mul (show Forms.Fits (2^u) u from le_rfl)
  have e : Forms.Fits (testSize s (2^u)) (testsBits s u) := (v.add v).add Forms.oneBit
  have c (x : Matrix J J ℚ) : x ∈ (algebra A l).toSubmodule ↔ ∀ i, tests A l i x=0 := by
    simpa using Filtered.kernel A l x
  obtain ⟨y,_⟩ := Elimination.solve g (equations h t le_rfl l) c e Forms.oneBit
  have k : Fintype.card ((J × J) ⊕ {p : J × J // ¬ l p.1 ≤ l p.2}) ≤ s*s+s*s := by
    rw [Fintype.card_sum,Fintype.card_prod]
    exact Nat.add_le_add_left ((Fintype.card_subtype_le _).trans_eq (Fintype.card_prod J J)) _
  have j : Built up.range.toAddSubgroup a (2^orderBits s u) (algebra A l).toSubmodule := by
    apply y.mono
    unfold orderBits Elimination.smallBits Elimination.costBits Elimination.sizeBits Pivot.inverseBits
    gcongr
    norm_num
  let H := short ((embed A l).range.toAddSubgroup ⊓
      (⊤ : Submodule ℚ (algebra A l)).toAddSubgroup) (Filtered.norm A l a) (2^orderBits s u:ℕ)
  have z : (algebra A l).toSubmodule ≤ H.map (algebra A l).toSubmodule.subtype := by
    apply j.trans
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨⟨x,rfl⟩,l₀⟩,p⟩
    let y : ring A l := ⟨x,l₀⟩
    exact ⟨embed A l y,member ⟨⟨y,rfl⟩,by trivial⟩ p,rfl⟩
  intro x _
  obtain ⟨b,g,t⟩ := z x.property
  exact (show b=x from Subtype.ext t) ▸ g

end WilliamsSSE.Paper.StableOrder
end
