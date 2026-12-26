import Paper.SchurSwap

/-! # Moving one pivot across a whole preceding block -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.SchurLift
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open TriangleSymbol
variable {R : Type} [CommRing R] {i j p q k N : ℕ} {l t : List ℕ}
open Scan Layers
variable {M B : Table (RingAt N)} {h : 0 < N}

theorem prepend {v : SG.Vector N} (e : t.Perm l) (u : p ∉ t)
    (w : lift k t (eliminate M p)=price h v*lift k l (eliminate M p)) :
    lift k (p::t) M=price h v*lift k (p::l) M := by
  rw [lift,lift,(family _).col_perm u (left M p) e]
  have z : (family _).row p (right M p) t=(family _).row p (right M p) l :=
    congrArg Inv.inv ((family _).dual.col_perm u _ e)
  rw [z,w,mul_assoc (price h v),← (price_comm h v _).left_comm]

def amount (h : 0 < N) (q : ℕ) : List ℕ → Table (RingAt N) → SG.Vector N
  | [], _ => 0
  | p::l, M => payment h M p q + amount h q l (eliminate M p)

def Ready (h : 0 < N) (q : ℕ) : List ℕ → Table (RingAt N) → Prop
  | [], _ => True
  | p::l, M => Legal h M p q ∧ Ready h q l (eliminate M p)

theorem slide (g : Ready h q l M) (nd : (q::(l++t)).Nodup)
    (kn : k ∉ q::(l++t)) :
    lift k (q::(l++t)) M=price h (amount h q l M)*lift k (l++q::t) M := by
  induction l generalizing M with
  | nil => rw [amount,price_zero,one_mul];rfl
  | cons p l ih =>
    rw [Ready] at g
    simp only [List.cons_append,List.nodup_cons,List.mem_cons,not_or] at nd kn
    have u : (q::(l++t)).Nodup := List.nodup_cons.mpr ⟨nd.1.2,nd.2.2⟩
    have v : k ∉ q::(l++t) := fun z =>
      (List.mem_cons.mp z).elim kn.1 kn.2.2
    have pn : p ∉ q::(l++t) := fun z =>
      (List.mem_cons.mp z).elim (Ne.symm nd.1.1) nd.2.1
    have z := prepend (p:=p) (List.perm_middle (a:=q) (l₁:=l) (l₂:=t)).symm pn (ih g.2 u v)
    rw [List.cons_append,List.cons_append,
      adjacent g.1 (Ne.symm nd.1.1) (Ne.symm kn.2.1) (Ne.symm kn.1)
        kn.2.2 nd.2.1 nd.1.2 nd.2.2,z,amount,price_add,mul_assoc]

end WilliamsSSE.Paper.SchurLift
end
