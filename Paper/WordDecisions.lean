import Paper.LinearMember
import Paper.WordCheck

/-! # Decidable membership at a fixed length, with one or both products fixed -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Words
open Williams Williams.Components Williams.PositiveDelay Matrix
open WilliamsSSE.Signed (Mat)
open Finset LinearSets
variable {m n r k l d : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat r r}
  {P : Mat m n} {Q : Mat n m} {U : Mat n r} {V : Mat r n}


def weightMat (m n : ℕ) : Mat m n →+ ℕ where
  toFun := mass
  map_zero' := by simp [mass]
  map_add' _ _ := by simp [mass,sum_add_distrib]

theorem weight_zero (x : Mat m n) (h : weightMat m n x = 0) : x = 0 := by
  ext i j
  exact Nat.eq_zero_of_le_zero ((le_mass x i j).trans h.le)

def weightPair (m n : ℕ) : Pair m n →+ ℕ where
  toFun z := mass z.1 + mass z.2
  map_zero' := by simp [mass]
  map_add' _ _ := by
    simp only [Prod.fst_add,Prod.snd_add,mass,Matrix.add_apply,sum_add_distrib]
    ac_rfl

theorem pair_zero (x : Pair m n) (h : weightPair m n x = 0) : x = 0 := by
  change mass x.1 + mass x.2 = 0 at h
  obtain ⟨a,b⟩ := Nat.add_eq_zero_iff.mp h
  exact Prod.ext (weight_zero _ a) (weight_zero _ b)

def productsDec (A : Mat m m) (B : Mat n n) (k : ℕ) (P : Mat m n) (Q : Mat n m) :
    Decidable (Products A B k P Q) :=
  @decidable_of_iff _ _ (Strip.semilinear (z:=(P,Q)))
    (decideMember (weightPair m n) pair_zero (Strip.productsAt A B k) (P,Q))

def first (m n : ℕ) : Form (Pair m n) (Mat m n) :=
  ⟨0,{ toFun := Prod.fst, map_zero' := rfl, map_add' := fun _ _ => rfl }⟩

def forward (A : Mat m m) (B : Mat n n) (k : ℕ) (P : Mat m n) :=
  ∃ Q, Products A B k P Q

def leftProducts (A : Mat m m) (B : Mat n n) (k : ℕ) :=
  (first m n).push (Strip.productsAt A B k)

theorem forward_iff : Member (leftProducts A B k) P ↔ forward A B k P := by
  rw [leftProducts,Form.push_iff]
  simp only [Strip.semilinear,first,Form.eval,zero_add]
  constructor
  · rintro ⟨⟨U,V⟩,h,rfl⟩
    exact ⟨V,h⟩
  · rintro ⟨Q,h⟩
    exact ⟨(P,Q),h,rfl⟩

def forwardDec (A : Mat m m) (B : Mat n n) (k : ℕ) (P : Mat m n) :
    Decidable (forward A B k P) :=
  @decidable_of_iff _ _ forward_iff
    (decideMember (weightMat m n) weight_zero (leftProducts A B k) P)

theorem length_exists : (Strip.productsAt A B k).Nonempty ↔ Length A B k := by
  rw [← LinearSets.inhabited]
  simp only [Strip.semilinear,Prod.exists,Length]

def lengthDec (A : Mat m m) (B : Mat n n) (k : ℕ) : Decidable (Length A B k) :=
  decidable_of_iff _ length_exists

end WilliamsSSE.Paper.Words
