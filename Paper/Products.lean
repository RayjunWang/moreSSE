import SSE

/-! # Products of a prescribed number of elementary equivalences -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Words
open Williams Williams.Components Williams.PositiveDelay Matrix
open WilliamsSSE.Signed (Mat)
open scoped Classical
variable {m n r k l d : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat r r}
  {P : Mat m n} {Q : Mat n m} {U : Mat n r} {V : Mat r n}


/-- Each generator has rectangular factors and arbitrary intermediate
order. Both products are retained, in opposite orders. -/
inductive Products : {m n : ℕ} → Mat m m → Mat n n → ℕ → Mat m n → Mat n m → Prop
  | nil {m : ℕ} (T : Mat m m) : Products T T 0 1 1
  | cons {m n r k : ℕ} (P : Mat m n) (Q : Mat n m) {T : Mat r r} {U : Mat n r} {V : Mat r n}
      (w : Products (Q*P) T k U V) : Products (P*Q) T (k+1) (P*U) (V*Q)

theorem Products.step (a : P*Q=A) (b : Q*P=B) : Products A B 1 P Q := by
  subst A B
  simpa using Products.cons P Q (.nil (Q*P))

theorem Products.lag (w : Products A B k P Q) : Lag A B P Q k := by
  induction w with
  | nil T => constructor <;> simp
  | @cons m n r k R S T P Q _ ih =>
    constructor
    · rw [Matrix.mul_assoc,← Matrix.mul_assoc S,ih.left,Matrix.mul_assoc]
    · rw [← Matrix.mul_assoc,ih.right,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc]
    · rw [Matrix.mul_assoc,← Matrix.mul_assoc P,ih.first,← Matrix.mul_assoc,pow_succ,
        ← commute (show (R*S)*R = R*(S*R) from Matrix.mul_assoc _ _ _)]
      simp only [Matrix.mul_assoc]
    · rw [Matrix.mul_assoc,← Matrix.mul_assoc S,ih.left,← Matrix.mul_assoc Q,ih.last,
        ← pow_succ]

theorem Products.join (w : Products A B k P Q) (v : Products B C l U V) :
    Products A C (k+l) (P*U) (V*Q) := by
  induction w with
  | nil => simpa using v
  | cons R S _ ih =>
    rw [Nat.succ_add,Matrix.mul_assoc,← Matrix.mul_assoc V]
    exact .cons R S (ih v)

theorem Products.reverse (w : Products A B k P Q) : Products B A k Q P := by
  induction w with
  | nil => exact .nil _
  | cons R S _ ih => exact ih.join (.step rfl rfl)

theorem Products.dual (w : Products A B k P Q) :
    Products Aᵀ Bᵀ k Qᵀ Pᵀ := by
  induction w with
  | nil => rw [transpose_one]; exact .nil _
  | cons R S _ ih =>
    simp only [transpose_mul] at ih ⊢
    exact .cons Sᵀ Rᵀ ih

def Length (A : Mat m m) (B : Mat n n) (k : ℕ) :=
  ∃ P Q, Products A B k P Q

theorem Length.lag (h : Length A B k) : ∃ P Q, Lag A B P Q k := by
  obtain ⟨P,Q,w⟩ := h
  exact ⟨P,Q,w.lag⟩

theorem Length.step (a : P*Q=A) (b : Q*P=B) : Length A B 1 :=
  ⟨P,Q,.step a b⟩

theorem Length.join (h : Length A B k) (w : Length B C l) : Length A C (k+l) := by
  obtain ⟨_,_,u⟩ := h
  obtain ⟨_,_,v⟩ := w
  exact ⟨_,_,u.join v⟩

theorem Length.reverse (h : Length A B k) : Length B A k := by
  obtain ⟨_,_,u⟩ := h
  exact ⟨_,_,u.reverse⟩

theorem Products.valid (w : Products A B k P Q) :
    ∃ z, ValidWord ⟨m,A⟩ ⟨n,B⟩ z ∧ z.length = k := by
  induction w with
  | nil => exact ⟨[],rfl,rfl⟩
  | @cons _ _t _ _ R S _ _ _ _ ih =>
    obtain ⟨z,h,hz⟩ := ih
    refine ⟨(_t,Checks.flatten R,Checks.flatten S)::z,?_,by rw [List.length_cons,hz]⟩
    rw [ValidWord,Checks.rectangle_flatten,Checks.rectangle_flatten]
    exact ⟨rfl,h⟩

theorem of_valid {x y : Square} {w : WilliamsSSE.Word} (h : ValidWord x y w) :
    Length x.2 y.2 w.length := by
  induction w generalizing x with
  | nil =>
    change x = y at h
    subst y
    exact ⟨_,_,.nil _⟩
  | cons a w ih =>
    obtain ⟨t,u,v⟩ := a
    rw [ValidWord] at h
    obtain ⟨P,Q,hp⟩ := ih h.2
    rw [h.1]
    exact ⟨_,_,.cons _ _ hp⟩

theorem length_iff :
    Length A B k ↔ ∃ z, ValidWord ⟨m,A⟩ ⟨n,B⟩ z ∧ z.length = k := by
  constructor
  · rintro ⟨_,_,w⟩
    exact w.valid
  · rintro ⟨z,h,rfl⟩
    exact of_valid h

end WilliamsSSE.Paper.Words
