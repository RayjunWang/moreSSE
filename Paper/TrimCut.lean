import Paper.Products

/-! # Trimming a word while retaining its two end products -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Words
open Williams Williams.Components Williams.PositiveDelay Matrix
open WilliamsSSE.Signed (Mat)
open scoped Classical
variable {m n r k l d : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat r r}
  {P : Mat m n} {Q : Mat n m} {U : Mat n r} {V : Mat r n}
open Finset
variable {I J K : Type}


theorem pos_mul [Fintype J] {R : Matrix I J ℕ} {S : Matrix J K ℕ} {i : I} {k : K} :
    0 < (R*S) i k ↔ ∃ j, 0 < R i j ∧ 0 < S j k := by
  rw [Matrix.mul_apply]
  constructor
  · intro h
    by_contra! e
    have : (∑ j, R i j * S j k) = 0 := by
      apply sum_eq_zero
      intro j _
      by_cases p : 0 < R i j
      · rw [Nat.eq_zero_of_le_zero (e j p),mul_zero]
      rw [Nat.eq_zero_of_le_zero (not_lt.mp p),zero_mul]
    exact h.ne' this
  · rintro ⟨j,p,q⟩
    exact (Nat.mul_pos p q).trans_le (single_le_sum (f:=fun v => R i v * S v k)
      (fun _ _ => Nat.zero_le _) (mem_univ j))

/-- At a level we keep the intersection of the attainable and
coattainable vertices. The numbering of the intersection is arbitrary. -/
structure Cut (F T : I → Prop) (e : J → I) : Prop where
  inj : Function.Injective e
  keep : ∀ j, F (e j) ∧ T (e j)
  onto : ∀ i, F i → T i → ∃ j, e j = i

theorem make_cut [Fintype I] (F T : I → Prop) :
    ∃ n, ∃ e : Fin n → I, Cut F T e := by
  let K := {i : I // F i ∧ T i}
  let w := (Fintype.equivFin K).symm
  refine ⟨_,fun j => (w j).val,Subtype.val_injective.comp w.injective,
    fun j => (w j).property,fun i f t => ?_⟩
  exact ⟨w.symm ⟨i,f,t⟩,congrArg Subtype.val (w.apply_symm_apply ⟨i,f,t⟩)⟩

theorem drop_zero [Fintype I] [Fintype J] {e : J → I} {F T : I → Prop}
    (a : Cut F T e) (f g : I → ℕ)
    (h : ∀ i, 0 < f i → 0 < g i → F i ∧ T i) :
    ∑ j, f (e j) * g (e j) = ∑ i, f i * g i := by
  have q : ∑ j, f (e j) * g (e j) = ∑ i ∈ univ.image e, f i * g i :=
    (sum_image (f:=fun i => f i * g i) a.inj.injOn).symm
  rw [q]
  apply sum_subset (subset_univ _)
  intro i _ hi
  by_contra hn
  have hl := Nat.pos_of_mul_pos_left (Nat.pos_of_ne_zero hn)
  have hr := Nat.pos_of_mul_pos_right (Nat.pos_of_ne_zero hn)
  obtain ⟨x,y⟩ := h i hr hl
  obtain ⟨j,z⟩ := a.onto i x y
  exact hi (mem_image.mpr ⟨j,mem_univ j,z⟩)

def along (F : I → Prop) (R : Matrix I J ℕ) (j : J) :=
  ∃ i, F i ∧ 0 < R i j

def back (T : I → Prop) (S : Matrix J I ℕ) (j : J) :=
  ∃ i, T i ∧ 0 < S j i

structure Closed (D : Matrix I I ℕ) (F T : I → Prop) : Prop where
  fwd : ∀ {i j}, F i → 0 < D i j → F j
  rev : ∀ {i j}, T j → 0 < D i j → T i

structure Covers (F T : I → Prop) (P : Matrix I J ℕ) (Q : Matrix J I ℕ) : Prop where
  into : ∀ j, along F P j
  out : ∀ j, back T Q j

theorem Closed.next {F T : Fin m → Prop} (c : Closed (P*Q) F T) :
    Closed (Q*P) (along F P) (back T Q) := by
  constructor
  · rintro i j ⟨x,hx,px⟩ h
    obtain ⟨k,q,p⟩ := pos_mul.mp h
    exact ⟨k,c.fwd hx (pos_mul.mpr ⟨i,px,q⟩),p⟩
  · rintro i j ⟨y,hy,qy⟩ h
    obtain ⟨k,q,p⟩ := pos_mul.mp h
    exact ⟨k,c.rev hy (pos_mul.mpr ⟨j,p,qy⟩),q⟩

theorem Covers.next {F T : Fin m → Prop} (a : Covers F T (P*U) (V*Q)) :
    Covers (along F P) (back T Q) U V := by
  constructor
  · intro z
    obtain ⟨i,f,g⟩ := a.into z
    obtain ⟨j,p,q⟩ := pos_mul.mp g
    exact ⟨j,⟨i,f,p⟩,q⟩
  · intro z
    obtain ⟨i,f,g⟩ := a.out z
    obtain ⟨j,p,q⟩ := pos_mul.mp g
    exact ⟨j,⟨i,f,q⟩,p⟩

end WilliamsSSE.Paper.Words
