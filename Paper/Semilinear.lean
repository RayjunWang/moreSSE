import Paper.StripEncode

/-! # Effective semilinearity for arbitrary endpoints at a fixed length -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Strip
open LinearSets Matrix Finset WilliamsSSE.Paper.Words
open WilliamsSSE.Signed (Mat)
variable {I M : Type} [AddCommMonoid M] {f : I → Prop}
  {X Y : Rect I I} {m n r k c : ℕ} {A : Mat m m} {B : Mat n n} {U : Mat m n} {V : Mat n m}


def listings (A : Mat m m) (B : Mat n n) (k c : ℕ) : ListOf (Pair m n) :=
  univ.biUnion fun r : Fin (c+1) =>
    univ.biUnion fun q : Pattern m n k c r => q.families A B

def productsAt (A : Mat m m) (B : Mat n n) (k : ℕ) : ListOf (Pair m n) :=
  if k = 0 then points (initial A B) else listings A B k (ceiling A B k)

theorem listed {z : Pair m n} :
    Member (listings A B k c) z ↔
      ∃ r : Fin (c+1), ∃ q : Pattern m n k c r, Member (q.families A B) z := by
  simp only [listings,member_union,mem_univ,true_and]

theorem semilinear {z : Pair m n} :
    Member (productsAt A B k) z ↔ Products A B k z.1 z.2 := by
  by_cases h : k = 0
  · subst k
    rw [productsAt,if_pos rfl,point_mem,initial_mem]
  rw [productsAt,if_neg h,listed]
  constructor
  · rintro ⟨r,q,p⟩
    obtain ⟨a,x,e,rfl⟩ := q.families_iff.mp p
    exact q.sound a x e (Nat.pos_of_ne_zero h)
  · intro w
    obtain ⟨I,_,_,D,p,t,⟨g⟩⟩ := limited w
    let e := (Fintype.equivFin I).symm
    let v := g.number e
    refine ⟨⟨_,Nat.lt_succ_of_le g.order⟩,v.frame,?_⟩
    have b := v.captures
    rwa [D.front_number,D.rear_number,p,t,Prod.mk.eta] at b

end WilliamsSSE.Paper.Strip
