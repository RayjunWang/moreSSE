import Paper.ProtectedCoding

/-! # Cardinality estimate for the two kinds of collisions -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Protected
open Williams Williams.Components Signed Periods Streams
open Matrix Function Finset
open Classical
variable {m n p d b k a i j r s w L u t : ℕ}
variable {A : Mat m m} {x y z : Seq m}
open Williams.Restriction.Windows (Same Repeats)

def start {F : Finset (Seq m)} : Cases d F → Fin d
  | .inl (t,_) | .inr (t,_) => t

theorem recover (hp : 0 < p) (e : d ≤ b*p+2*p) (v : b*p ≤ d)
    (h : width p k ≤ d) (C : Coding A p b d) (F : Finset (Seq m)) (c : Cases d F) :
    ∃ a, a+k ≤ b ∧ ∀ x y, Bad C k F c x → Bad C k F c y → Outside a k x y → x=y := by
  obtain ⟨L,j,r,hL,hj,ht⟩ := linear (start c) h
  obtain ⟨a,g,l,u⟩ := position hp e hL
  refine ⟨a,g,?_⟩
  intro x y f z t
  have w := beyond (C:=C) t l u
  apply C.read
  rcases c with ⟨t₁,u₁⟩|⟨t₁,z₁⟩
  · have q := forced ht hj (C.closed x) (C.closed y) f.2.2 z.2.2 f.1 f.2.1 w
    exact fun i hi => q i (hi.trans_le v)
  intro i hi
  by_cases f₁ : i<L ∨ L+width p k ≤ i
  · exact w _ (hi.trans_le v) f₁
  exact duplicate ht hj (C.closed x) (C.closed y) (z:=z₁.val) f z i (by omega) (by omega)

theorem select (hp : 0 < p) (e : d ≤ b*p+2*p) (v : b*p ≤ d)
    (h : width p k ≤ d) (C : Coding A p b d) (F : Finset (Seq m))
    (f : d*d + d*F.card < 2^k) :
    ∃ x, ∀ c, ¬Bad C k F c x :=
  avoid _ (by simpa [Cases,Fintype.card_sum,Fintype.card_prod] using f)
    (recover hp e v h C F)

theorem echo_free {F : Finset (Seq m)} {C : Coding A p b d} {g : Bits b}
    (a : ∀ c, ¬Bad C k F c g) (t : Fin d) (u : ℕ)
    (f : 0 < u) (e : u < d) (b : u + width p k ≤ d) :
    ¬ Echo d t.val u (2*width p k) (C.feed g) :=
  fun h => a (.inl (t,⟨u,e⟩)) ⟨f,b,h⟩

end WilliamsSSE.Paper.Protected
end
