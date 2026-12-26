import Paper.WordPair

/-! # Specializing a linear family at natural coefficients -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Words
open Williams Williams.Components Williams.PositiveDelay Matrix
open WilliamsSSE.Signed (Mat)
open Finset
variable {m n r k l d : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat r r}
  {P : Mat m n} {Q : Mat n m} {U : Mat n r} {V : Mat r n}


open LinearSets

def familyPoint (b : LinearSets.Family (Pair m n)) (c : b.2 → ℕ) : Pair m n :=
  b.1 + ∑ i : b.2, c i • i.val

theorem represented {z : Pair m n} :
    Products A B k z.1 z.2 ↔
    ∃ b ∈ Strip.productsAt A B k, ∃ c : b.2 → ℕ, familyPoint b c = z := by
  rw [← Strip.semilinear]
  constructor
  · rintro ⟨b,h,s,g,rfl⟩
    obtain ⟨c,rfl⟩ := LinearSets.Span.linear.mp g
    exact ⟨b,h,c,rfl⟩
  rintro ⟨b,h,c,rfl⟩
  exact ⟨b,h,_,LinearSets.Span.linear.mpr ⟨c,rfl⟩,rfl⟩

/-- Produces a word for any component of the finite union and any coefficient tuple. -/
def produce (A : Mat m m) (B : Mat n n) (k : ℕ) (b : ↥(Strip.productsAt A B k))
    (c : b.val.2 → ℕ) : WilliamsSSE.Word :=
  recover A B k (familyPoint b.val c) (represented.mpr ⟨_,b.property,c,rfl⟩)

theorem produce_spec (b : ↥(Strip.productsAt A B k)) (c : b.val.2 → ℕ) :
    let w := produce A B k b c
    ValidWord ⟨_,A⟩ ⟨_,B⟩ w ∧ w.length = k ∧ inspect B w A = {familyPoint b.val c} := by
  have x := recovered (z:=familyPoint b.val c) (A:=A) (B:=B) (k:=k)
    (represented.mpr ⟨_,b.property,c,rfl⟩)
  exact ⟨x.1,x.2.1,inspect_eq x.2.2⟩

end WilliamsSSE.Paper.Words
end
