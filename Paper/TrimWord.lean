import Paper.TrimStep

/-! # No zero outer products are needed if the right endpoint is essential -/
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


inductive Reduced : {m n : ℕ} → Mat m m → Mat n n → ℕ → Mat m n → Mat n m → Prop
  | nil {m : ℕ} (T : Mat m m) : Reduced T T 0 1 1
  | cons {m n r k : ℕ} (P : Mat m n) (Q : Mat n m) {T : Mat r r} {U : Mat n r} {V : Mat r n}
      (nz : Proper P Q) (w : Reduced (Q*P) T k U V) :
      Reduced (P*Q) T (k+1) (P*U) (V*Q)

theorem Reduced.products (p : Reduced A B k P Q) : Products A B k P Q := by
  induction p with
  | nil => exact .nil _
  | cons R S _ _ ih => exact .cons R S ih

theorem Reduced.single (b : Proper P Q) (f : P*Q=A) (g : Q*P=B) :
    Reduced A B 1 P Q := by
  subst A B
  simpa using Reduced.cons P Q b (.nil (Q*P))

theorem Reduced.head (f : Proper P Q) (w : Reduced B C k U V)
    (a : P*Q=A) (b : Q*P=B) : Reduced A C (k+1) (P*U) (V*Q) := by
  subst A B
  exact .cons P Q f w

theorem cut_word (p : Products A B (k+1) P Q) (c : Closed A F T) (a : Cut F T e)
    (h : Covers F T P Q) :
    Reduced (A.submatrix e e) B (k+1) (P.submatrix e id) (Q.submatrix id e) := by
  induction k generalizing m F T u with
  | zero =>
    cases p with
    | cons R S w =>
      generalize eq : S*R = E at w
      cases w
      rw [← eq]
      simp only [Matrix.mul_one,Matrix.one_mul] at h ⊢
      have b : Cut (along F R) (back T S) id :=
        ⟨Function.injective_id,fun i => ⟨h.into i,h.out i⟩,fun i _ _ => ⟨i,rfl⟩⟩
      exact .single (c.proper a b) (left_product a b) (c.right_product a b)
  | succ k ih =>
    cases p with
    | cons R S w =>
      obtain ⟨v,g,b⟩ := make_cut (along F R) (back T S)
      have r := ih w c.next b h.next
      rw [← c.forward a b h w,← c.reverse a b h w]
      exact .head (c.proper a b) r (left_product a b) (c.right_product a b)

theorem Proper.comp (p : Proper P Q) (q : Proper U V) : Proper (P*U) (V*Q) := by
  intro j
  obtain ⟨⟨i,h⟩,⟨k,g⟩⟩ := q j
  obtain ⟨a,b⟩ := (p i).1
  obtain ⟨u,v⟩ := (p k).2
  exact ⟨⟨a,pos_mul.mpr ⟨i,b,h⟩⟩,⟨u,pos_mul.mpr ⟨k,g,v⟩⟩⟩

theorem Proper.powers (p : Proper B B) (k : ℕ) : Proper (B^k) (B^k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact fun j => ⟨⟨j,by simp⟩,⟨j,by simp⟩⟩
  | succ k ih =>
    simpa only [← pow_succ,← pow_succ'] using ih.comp p

theorem Products.trim (p : Products A B k P Q) (nz : Proper B B) : Reduced A B k P Q := by
  cases k with
  | zero => cases p; exact .nil _
  | succ k =>
    have f := nz.powers (k+1)
    rw [← p.lag.last] at f
    have g : Covers (fun _ => True) (fun _ => True) P Q := by
      constructor
      · intro j
        obtain ⟨_,h⟩ := (f j).1
        obtain ⟨a,_,q⟩ := pos_mul.mp h
        exact ⟨a,trivial,q⟩
      · intro j
        obtain ⟨_,h⟩ := (f j).2
        obtain ⟨a,q,_⟩ := pos_mul.mp h
        exact ⟨a,trivial,q⟩
    exact cut_word p ⟨fun _ _ => trivial,fun _ _ => trivial⟩
      (e:=id) ⟨Function.injective_id,fun _ => ⟨trivial,trivial⟩,fun i _ _ => ⟨i,rfl⟩⟩ g

end WilliamsSSE.Paper.Words
