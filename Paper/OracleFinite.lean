import Paper.OracleSearch

/-! # Guarding the primitive test on arbitrary numbered graphs -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Recognize
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open Signed LocalTest Tables Matrix Finset
variable {m n r k d b : ℕ} {A : Mat m m} {B : Mat n n}
  {U : Mat m n} {V : Mat n m}


def bounded (A : Mat m m) : Prop :=
  0 < m ∧ ∃ i : Fin (2^(m*m)+1), 0 < i.val ∧ ∀ x y, (A^i.val) x y ≠ 0

theorem bounded_iff : bounded A ↔ PrimitiveGraph A := by
  constructor
  · rintro ⟨u,i,p,h⟩
    exact ⟨⟨⟨0,u⟩⟩,_,p,h⟩
  · intro h
    obtain ⟨d,p,t,w⟩ := Growth.positive_bound h
    obtain ⟨i⟩ := h.1
    exact ⟨Nat.zero_lt_of_lt i.isLt,⟨d,Nat.lt_succ_of_le t⟩,p,w⟩

def finiteSome {I : Type} [Fintype I] {P : I → Prop} (_t : DecidablePred P) :
    Decidable (∃ i, P i) := by infer_instance

instance isPrimitive (A : Mat m m) : Decidable (PrimitiveGraph A) := by
  refine @decidable_of_iff _ _ bounded_iff ?_
  unfold bounded
  refine both inferInstance ?_
  apply finiteSome
  intro i
  refine both inferInstance ?_
  apply finiteAll;intro x;apply finiteAll;intro y;infer_instance

def test (A : Mat m m) (B : Mat n n) (U : Mat m n) : Bool :=
  if h : PrimitiveGraph A ∧ PrimitiveGraph B ∧ ordered A B (ints U) = true
  then primitive A B (product A B (ints U)) h.1 h.2.1 (computed_pair h.2.2).2.1
  else false

theorem requested_lag (p : Lag A B U V k) :
    Requested A B (ints U) ↔ Realizes A B U := by
  constructor
  · rintro ⟨d,W,v,e⟩
    have g : A^d * U = W := by
      apply ints_inj
      rw [Components.commute p.left,ints_mul,ints_pow,e]
    exact ⟨d,g.symm ▸ v⟩
  · rintro ⟨d,h⟩
    exact ⟨d,_,h,by rw [Components.commute p.left,ints_mul,ints_pow]⟩

theorem accurate (x : PrimitiveGraph A) (y : PrimitiveGraph B) (p : Lag A B U V k) :
    test A B U = true ↔ Realizes A B U := by
  have h : ordered A B (ints U) = true :=
    ordered_iff.mpr ⟨0,_,_,_,Nat.add_pos_left Nat.one_pos _,p.delay 1,by simp⟩
  rw [test,dif_pos (And.intro x (And.intro y h)),decides,
    ← requested_lag p,prescribed_word_iff,and_iff_right h]

end WilliamsSSE.Paper.Recognize
