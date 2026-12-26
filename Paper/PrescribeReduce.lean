import Paper.PrescribeDelete
import Paper.AlgorithmInput

/-! # Testing arbitrary prescribed products with a signed primitive procedure -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Prescription
open Matrix Williams Williams.PositiveDelay WilliamsSSE.Linear
open Williams.Components hiding Allowed Recurrent Phases
open WilliamsSSE.Paper.Pivot (Z)
variable {m n a b k t l : ℕ} {A : Matrix (Fin m) (Fin m) ℕ} {B : Matrix (Fin n) (Fin n) ℕ}
  {R : Z m n}

theorem admissible (q : PosLag.Possible A B R) : Admissible A B (trimmed B R) := by
  obtain ⟨a,l,_,h⟩ := q
  have g := h.clear
  obtain ⟨U,V,r,e⟩ := h
  refine ⟨g,a,_,_,_,(r.flip.delay n).flip,?_⟩
  rw [ints_mul,ints_pow,intertwine g,trimmed,Fintype.card_fin,
    intertwine (PositiveDelay.lag_iff.mpr r).forward,e,Matrix.mul_assoc,Matrix.mul_assoc,
    ← pow_add,← pow_add,Nat.add_comm a]

theorem requested_iff : Requested A B R ↔ PosLag.Possible A B R ∧ Lifts A B (trimmed B R) := by
  constructor
  · intro q
    have g := trimmed_comm q
    obtain ⟨a,U,w,t⟩ := q
    obtain ⟨l,V,z,e,f⟩ := reverse_word w
    have r : Lag A B U V l := ⟨w.comm,z.comm,e,f⟩
    refine ⟨⟨a,1+l,by omega,_,_,r.delay 1,t⟩,a,_,w.join (Action.Word.delay B n),?_⟩
    rw [intertwine g,trimmed,Fintype.card_fin,ints_mul,ints_pow,t,Matrix.mul_assoc,
      Matrix.mul_assoc,← pow_add,← pow_add,Nat.add_comm a]
  rintro ⟨p,k,U,w,t⟩
  rw [intertwine (admissible p).intertwines,trimmed,Matrix.mul_assoc,← pow_add] at t
  exact ⟨_,U,w,t⟩

def verify (test : Test) (A : Matrix (Fin m) (Fin m) ℕ) (B : Matrix (Fin n) (Fin n) ℕ) (R : Z m n) :=
  IntegerAlgorithm.lagPossible A B R &&
    remove test (m+n) A B (IntegralDet.matrix (R * IntegerAlgorithm.zpow (ints B) n))

theorem verify_iff {test : Test} (ok : Correct test) :
    verify test A B R = true ↔ Requested A B R := by
  have e : IntegralDet.matrix (R * IntegerAlgorithm.zpow (ints B) n) = trimmed B R := by
    rw [IntegralDet.matrix_eq,IntegerAlgorithm.zpow_eq,trimmed,Fintype.card_fin]
  rw [verify,Bool.and_eq_true,IntegerAlgorithm.lagPossible_iff,e,requested_iff]
  exact and_congr_right fun p => remove_iff ok (admissible p) (by simp)

end WilliamsSSE.Paper.Prescription
