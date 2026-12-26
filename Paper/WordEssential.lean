import Paper.WordReduced

/-! # Finiteness and completeness with either essential endpoint -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Words
open Williams Williams.Components Williams.PositiveDelay Matrix
open WilliamsSSE.Signed (Mat)
open Finset
variable {m n r k l d : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat r r}
  {P : Mat m n} {Q : Mat n m} {U : Mat n r} {V : Mat r n}


theorem reduced_right (p : Proper B B) :
    (P,Q) ∈ reducedAt k A B ↔ Products A B k P Q :=
  ⟨fun h => (reduced_sound h).products,fun h => reduced_complete (h.trim p)⟩

theorem reduced_left (p : Proper A A) :
    (Q,P) ∈ reducedAt k B A ↔ Products A B k P Q :=
  ⟨fun h => ((reduced_right p).mp h).reverse,fun h => (reduced_right p).mpr h.reverse⟩

def essentialPairs (A : Mat m m) (B : Mat n n) (k : ℕ) :=
  if Proper B B then reducedAt k A B else (reducedAt k B A).image Prod.swap

theorem essential_iff (p : Proper A A ∨ Proper B B) (v : Pair m n) :
    v ∈ essentialPairs A B k ↔ Products A B k v.1 v.2 := by
  rcases v with ⟨P,Q⟩
  unfold essentialPairs
  split
  · exact reduced_right (by assumption)
  rename_i h
  rw [← reduced_left (p.resolve_right h),mem_image]
  constructor
  · rintro ⟨⟨M,N⟩,b,e⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact b
  exact fun e => ⟨_,e,rfl⟩

theorem essential_finite (p : Proper A A ∨ Proper B B) :
    {v : Pair m n | Products A B k v.1 v.2}.Finite := by
  have t := (essentialPairs A B k).finite_toSet
  exact t.subset fun v h => (essential_iff p v).mpr h

end WilliamsSSE.Paper.Words
end
