import Paper.WordPoint

/-! # Semilinear description directly in terms of finite words -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Words
open Williams Williams.Components Williams.PositiveDelay Matrix
open WilliamsSSE.Signed (Mat)
open Finset
variable {m n r k l d : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat r r}
  {P : Mat m n} {Q : Mat n m} {U : Mat n r} {V : Mat r n}


open LinearSets

theorem exact_pair {z : Pair m n} :
    (∃ w : WilliamsSSE.Word, ValidWord ⟨_,A⟩ ⟨_,B⟩ w ∧ w.length = k ∧
      inspect B w A = {z}) ↔
    ∃ b : ↥(Strip.productsAt A B k), ∃ c : b.val.2 → ℕ, familyPoint b.val c = z := by
  constructor
  · rintro ⟨w,_,rfl,e⟩
    have h := (inspect_ok (B:=B) (A:=A) (w:=w) (z:=z) (by rw [e,mem_singleton])).2
    obtain ⟨b,p,c,r⟩ := represented.mp h
    exact ⟨⟨b,p⟩,c,r⟩
  rintro ⟨b,c,rfl⟩
  exact ⟨_,produce_spec b c⟩

end WilliamsSSE.Paper.Words
end
