import Paper.CornerClearing

/-! # Localized corner isomorphisms and their inverse matrices -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order WilliamsSSE.Lattice Module Matrix
variable {E : Type} [Ring E] [Algebra ℚ E] {Λ : Subring E}
  {e f g x y z t : E} {n s d k : ℕ} {o : Basis (Fin s) ℚ E}
  {b : Basis (Fin n) ℚ (part e)} {c : Basis (Fin n) ℚ (part f)}
  {X Y : Forms.Tuple (Option (Fin s)) n} {P Q : Local.Mat n}

structure Pair (Λ : Subring E) (z e f : E) where
  forward : E
  back : E
  src : Arrow e f forward
  dst : Arrow f e back
  left : forward * back = e
  right : back * forward = f
  start : Inside Λ z forward
  finish : Inside Λ z back

def Pair.matrix (b : Basis (Fin n) ℚ (part e)) (c : Basis (Fin n) ℚ (part f))
    (r : Pair Λ z e f) := array b c r.src

def Pair.flip (r : Pair Λ z e f) : Pair Λ z f e :=
  ⟨r.back,r.forward,r.dst,r.src,r.right,r.left,r.finish,r.start⟩

theorem Pair.iso (u : Data Λ o e b) (v : Data Λ o f c) (h : z ∈ Λ) (a : ∀ y, Commute z y)
    (r : Pair Λ z e f) :
    Local.Iso (Local.coeff o z) (model o c) (model o b) (r.matrix b c) (r.flip.matrix c b) := by
  refine ⟨⟨?_,?_,law u v r.src⟩,(clears u v h a _).mpr r.start,(clears v u h a _).mpr r.finish⟩
  · rw [matrix,matrix,multiply,identify c v.fixed]
    exact r.right
  rw [matrix,matrix,multiply,identify b u.fixed]
  exact r.left

theorem exact_pair (u : Data Λ o e b) (v : Data Λ o f c) (h : z ∈ Λ)
    (a : ∀ y, Commute z y) :
    Local.Iso (Local.coeff o z) (model o c) (model o b) P Q ↔
      ∃ r : Pair Λ z e f, r.matrix b c = P ∧ r.flip.matrix c b = Q := by
  constructor
  · intro p
    obtain ⟨x,s,rfl⟩ := recover u v p.law
    obtain ⟨y,t,rfl⟩ := recover v u p.symm.law
    have q := p.right
    have w := p.left
    rw [multiply,identify b u.fixed] at q
    rw [multiply,identify c v.fixed] at w
    exact ⟨⟨x,y,s,t,q,w,(clears u v h a s).mp p.src,(clears v u h a t).mp p.dst⟩,rfl,rfl⟩
  rintro ⟨r,rfl,rfl⟩
  exact r.iso u v h a

end WilliamsSSE.Paper.Corner
end
