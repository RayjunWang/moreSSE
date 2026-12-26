import Paper.WordCheck

/-! # Fixed products on arbitrary finite sets and on numbered levels -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Recognize
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open Signed LocalTest Tables Matrix Finset
variable {m n r k d b : ℕ} {A : Mat m m} {B : Mat n n}
  {U : Mat m n} {V : Mat n m}


open Words

theorem pair_to_word (p : Products A B k U V) : Action.Word A B U := by
  induction p with
  | nil X => exact Action.Word.step 1 X (by simp) (by simp)
  | cons P Q _ ih => exact (Action.Word.pair P Q).join ih

theorem number_word {I J : Type} [Fintype I] [Fintype J]
    {A : Matrix I I ℕ} {B : Matrix J J ℕ} {U : Matrix I J ℕ}
    (p : Action.Word A B U) (e : Fin m ≃ I) (f : Fin n ≃ J) :
    ∃ k V, Products (A.submatrix e e) (B.submatrix f f) k (U.submatrix e f) V := by
  induction p generalizing m n with
  | pair R Q =>
    exact ⟨1,Q.submatrix f e,.step (submatrix_mul_equiv ..) (submatrix_mul_equiv ..)⟩
  | @join I J K _ _ _ A B C P Q _ _ a b =>
    let g := (Fintype.equivFin J).symm
    obtain ⟨_,_,u⟩ := a e g
    obtain ⟨_,_,v⟩ := b g f
    have w := u.join v
    rw [submatrix_mul_equiv] at w
    exact ⟨_,_,w⟩

theorem word_iff : Action.Word A B U ↔ ∃ k V, Products A B k U V := by
  constructor
  · intro h
    exact number_word h (.refl _) (.refl _)
  · rintro ⟨_,_,p⟩
    exact pair_to_word p

abbrev Offer := ℕ × WilliamsSSE.Word

def offers (A : Mat m m) (B : Mat n n) (U : Mat m n) (p : Offer) :=
  ∃ z ∈ Words.inspect B p.2 A, z.1 = A^p.1 * U

instance offers_dec (A : Mat m m) (B : Mat n n) (U : Mat m n) (p : Offer) :
    Decidable (offers A B U p) := by unfold offers; infer_instance

theorem offers_iff : (∃ p, offers A B U p) ↔ Realizes A B U := by
  constructor
  · rintro ⟨⟨d,w⟩,z,h,e⟩
    refine ⟨d,?_⟩
    rw [← show z.1 = A^d * U from e]
    exact pair_to_word (inspect_ok h).2
  · rintro ⟨d,h⟩
    obtain ⟨k,V,p⟩ := word_iff.mp h
    obtain ⟨w,_,t⟩ := p.realized
    exact ⟨(d,w),_,t,rfl⟩

theorem requested_iff {R : Matrix (Fin m) (Fin n) ℤ} :
    Requested A B R ↔ ∃ k a P Q, Products A B k P Q ∧ ints P = R * ints B ^ a := by
  constructor
  · rintro ⟨a,P,t,e⟩
    obtain ⟨k,Q,w⟩ := word_iff.mp t
    exact ⟨k,a,P,Q,w,e⟩
  · rintro ⟨k,a,P,Q,w,e⟩
    exact ⟨a,P,pair_to_word w,e⟩

end WilliamsSSE.Paper.Recognize
