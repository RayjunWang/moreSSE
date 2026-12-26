import Paper.TrimCut

/-! # A cut at the next level preserves both factorizations -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Words
open Williams Williams.Components Williams.PositiveDelay Matrix
open WilliamsSSE.Signed (Mat)
open scoped Classical
variable {m n r k l d : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat r r}
  {P : Mat m n} {Q : Mat n m} {U : Mat n r} {V : Mat r n}
open Finset
variable {I J K : Type}

variable {F T : Fin m → Prop} {u v : ℕ}
  {e : Fin u → Fin m} {g : Fin v → Fin n}

def Proper (P : Matrix I J ℕ) (Q : Matrix J I ℕ) :=
  ∀ j, (∃ i, 0 < P i j) ∧ ∃ i, 0 < Q j i

theorem Closed.proper (c : Closed (P*Q) F T) (a : Cut F T e)
    (b : Cut (along F P) (back T Q) g) : Proper (P.submatrix e g) (Q.submatrix g e) := by
  intro j
  obtain ⟨⟨i,f,p⟩,⟨k,t,q⟩⟩ := b.keep j
  have l := pos_mul.mpr (show ∃ j, 0 < P i j ∧ 0 < Q j k from ⟨_,p,q⟩)
  obtain ⟨w,rfl⟩ := a.onto i f (c.rev t l)
  obtain ⟨z,rfl⟩ := a.onto k (c.fwd f l) t
  exact ⟨⟨w,p⟩,⟨z,q⟩⟩

theorem left_product (a : Cut F T e) (b : Cut (along F P) (back T Q) g) :
    P.submatrix e g * Q.submatrix g e = (P*Q).submatrix e e := by
  ext i j
  exact drop_zero b (fun w => P (e i) w) (fun w => Q w (e j))
    (fun _ p q => ⟨⟨_,(a.keep i).1,p⟩,⟨_,(a.keep j).2,q⟩⟩)

theorem Closed.right_product (c : Closed (P*Q) F T) (a : Cut F T e)
    (b : Cut (along F P) (back T Q) g) :
    Q.submatrix g e * P.submatrix e g = (Q*P).submatrix g g := by
  ext i j
  apply drop_zero a (fun w => Q (g i) w) (fun w => P w (g j))
  intro w q p
  obtain ⟨x,hx,k⟩ := (b.keep i).1
  obtain ⟨y,hy,l⟩ := (b.keep j).2
  exact ⟨c.fwd hx (pos_mul.mpr ⟨_,k,q⟩),c.rev hy (pos_mul.mpr ⟨_,p,l⟩)⟩

theorem Closed.power (c : Closed A F T) (k : ℕ) : Closed (A^k) F T := by
  induction k with
  | zero =>
    rw [pow_zero]
    have r {i j : Fin m} (h : 0 < (1:Mat m m) i j) : i = j :=
      Classical.byContradiction fun hn => by simp [hn] at h
    exact ⟨fun hi h => r h ▸ hi,fun hj h => (r h).symm ▸ hj⟩
  | succ k ih =>
    rw [pow_succ]
    constructor
    · intro _ _ f h
      obtain ⟨_,p,q⟩ := pos_mul.mp h
      exact c.fwd (ih.fwd f p) q
    · intro _ _ t h
      obtain ⟨_,p,q⟩ := pos_mul.mp h
      exact ih.rev (c.rev t q) p

theorem Closed.forward (c : Closed (P*Q) F T) (a : Cut F T e)
    (b : Cut (along F P) (back T Q) g) (h : Covers F T (P*U) (V*Q))
    (w : Products (Q*P) C k U V) :
    P.submatrix e g * U.submatrix g id = (P*U).submatrix e id := by
  ext i j
  apply drop_zero b (fun w => P (e i) w) (fun w => U w j)
  intro y p q
  obtain ⟨z,t,l⟩ := h.next.out j
  refine ⟨⟨_,(a.keep i).1,p⟩,(c.next.power k).rev t ?_⟩
  rw [← w.lag.first]
  exact pos_mul.mpr ⟨_,q,l⟩

theorem Closed.reverse (c : Closed (P*Q) F T) (a : Cut F T e)
    (b : Cut (along F P) (back T Q) g) (h : Covers F T (P*U) (V*Q))
    (w : Products (Q*P) C k U V) :
    V.submatrix id g * Q.submatrix g e = (V*Q).submatrix id e := by
  ext i j
  apply drop_zero b (fun w => V i w) (fun w => Q w (e j))
  intro y p q
  obtain ⟨z,t,l⟩ := h.next.into i
  refine ⟨(c.next.power k).fwd t ?_,⟨_,(a.keep j).2,q⟩⟩
  rw [← w.lag.first]
  exact pos_mul.mpr ⟨_,l,p⟩

end WilliamsSSE.Paper.Words
