import Paper.SmallInverse
import SSE

/-! # Prescribed nonnegative shift equivalence after an arbitrary initial delay -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.PosLag
open Matrix Williams.Components Williams.PositiveDelay
open WilliamsSSE.Paper.Pivot (Z small_inverse inverseBits)
variable {m n a b t d k l h r u v : ℕ} {δ : ℤ}
  {A : Matrix (Fin m) (Fin m) ℕ} {B : Matrix (Fin n) (Fin n) ℕ}
  {R Y : Z m n} {W V : Z n m}

def At (A : Matrix (Fin m) (Fin m) ℕ) (B : Matrix (Fin n) (Fin n) ℕ)
    (R : Z m n) (a l : ℕ) :=
  ∃ U V, Lag A B U V l ∧ ints U = R * ints B ^ a

def Possible (A : Matrix (Fin m) (Fin m) ℕ) (B : Matrix (Fin n) (Fin n) ℕ)
    (R : Z m n) := ∃ a l, 0 < l ∧ At A B R a l

theorem At.more (p : At A B R a l) (t : ℕ) : At A B R a (t+l) := by
  obtain ⟨U,V,h,e⟩ := p
  exact ⟨U,_,h.delay t,e⟩

theorem At.clear (p : At A B R a l) : ints A * trimmed B R = trimmed B R * ints B := by
  obtain ⟨U,V,h,e⟩ := p
  have q := (Williams.PositiveDelay.lag_iff.mpr h).forward
  rw [e] at q
  have j : (ints A*R-R*ints B)*ints B^a = 0 := by
    rw [Matrix.sub_mul,Matrix.mul_assoc,Matrix.mul_assoc R,← pow_succ',pow_succ,
      ← Matrix.mul_assoc R,q,sub_self]
  have z := clear_right j le_rfl
  rw [Matrix.sub_mul,Matrix.mul_assoc,Matrix.mul_assoc R,← pow_succ',pow_succ,
    ← Matrix.mul_assoc R,sub_eq_zero] at z
  exact z

theorem At.signed (p : At A B R a l) :
    ∃ V, Signed (ints A) (ints B) (trimmed B R) V (n+l) ∧
      Delays (ints A) (ints B) (trimmed B R) V := by
  have q := p.clear
  obtain ⟨U,V,f,w⟩ := p
  have e : ints A^a * trimmed B R = ints U * ints B^n := by
    rw [intertwine q,trimmed,Fintype.card_fin,w,Matrix.mul_assoc,Matrix.mul_assoc,← pow_add,
      ← pow_add,Nat.add_comm a]
  have h := Williams.PositiveDelay.lag_iff.mpr f
  refine ⟨ints B^a * ints V,⟨q,(h.delay 0 a).reverse,?_,?_⟩,
    ⟨a,0,?_,?_⟩⟩
  · rw [← Matrix.mul_assoc,← intertwine q,e,Matrix.mul_assoc,intertwine h.reverse,
      ← Matrix.mul_assoc,h.first,← pow_add,Nat.add_comm]
  · rw [intertwine h.reverse,Matrix.mul_assoc,e,← Matrix.mul_assoc,h.second,← pow_add,Nat.add_comm]
  · rw [e]
    exact (good_ints _).mul ((good_ints _).pow _)
  · rw [pow_zero,Matrix.one_mul]
    exact ((good_ints _).pow _).mul (good_ints _)

end WilliamsSSE.Paper.PosLag
