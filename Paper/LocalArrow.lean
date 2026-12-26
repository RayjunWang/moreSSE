import Paper.FormsGraph

/-! # Rational changes of basis and the two clearing conditions -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Local
open Matrix Module WilliamsSSE.Lattice Forms
variable {ι : Type} {n K N H R d δ k : ℕ}
  {X Y Z : Tuple ι n} {w : ι → ℤ} {A B : Forms.Square n}

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℚ
variable {P Q U W : Mat n}

def Whole (P : Mat n) := ∃ A : Forms.Square n, rational n A = P

theorem Whole.mul (h : Whole P) (q : Whole Q) : Whole (P*Q) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := q
  exact ⟨_,map_mul _ a b⟩

structure Arrow (X Y : Tuple ι n) (P Q : Mat n) : Prop where
  left : P*Q=1
  right : Q*P=1
  law : ∀ i, rational n (X i) * P = P * rational n (Y i)

theorem Arrow.symm (e : Arrow X Y P Q) : Arrow Y X Q P := by
  refine ⟨e.right,e.left,fun i => ?_⟩
  calc
    _ = Q*(P*rational n (Y i))*Q := by rw [← mul_assoc,e.right,one_mul]
    _ = _ := by rw [← e.law,← mul_assoc,mul_assoc,e.left,mul_one]

theorem Arrow.trans (e : Arrow X Y P Q) (h : Arrow Y Z U W) : Arrow X Z (P*U) (W*Q) :=
  ⟨by rw [mul_assoc,← mul_assoc U,h.left,one_mul,e.left],
   by rw [mul_assoc,← mul_assoc Q,e.right,one_mul,h.right],
   fun i => by rw [← mul_assoc,e.law,mul_assoc,h.law,mul_assoc]⟩

variable [Fintype ι]

def value (w : ι → ℤ) (X : Tuple ι n) : Forms.Square n := ∑ i, w i • X i
def clock (w : ι → ℤ) (X : Tuple ι n) := rational n (value w X)

theorem Arrow.time (e : Arrow X Y P Q) (w : ι → ℤ) :
    clock w X * P = P * clock w Y := by
  simp only [clock,value,map_sum,map_zsmul,Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,
     Matrix.mul_smul,e.law]

theorem Arrow.power (e : Arrow X Y P Q) (w : ι → ℤ) (k : ℕ) :
    clock w X ^ k * P = P * clock w Y ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ,mul_assoc,e.time,← mul_assoc,ih,mul_assoc]

def Clears (w : ι → ℤ) (X : Tuple ι n) (P : Mat n) :=
  ∃ k : ℕ, Whole (clock w X ^ k * P)

theorem whole (h : Whole P) (w : ι → ℤ) (X : Tuple ι n) : Clears w X P :=
  ⟨0,by rwa [pow_zero,one_mul]⟩

theorem Clears.comp (e : Arrow X Y P Q) (h : Clears w X P) (v : Clears w Y U) :
    Clears w X (P*U) := by
  obtain ⟨k,p⟩ := h
  obtain ⟨l,u⟩ := v
  refine ⟨k+l,?_⟩
  rw [pow_add,mul_assoc,← mul_assoc (clock w X^l),e.power,mul_assoc P,← mul_assoc]
  exact p.mul u

structure Iso (w : ι → ℤ) (X Y : Tuple ι n) (P Q : Mat n) : Prop extends Arrow X Y P Q where
  src : Clears w X P
  dst : Clears w Y Q

theorem Iso.symm (e : Iso w X Y P Q) : Iso w Y X Q P := ⟨e.toArrow.symm,e.dst,e.src⟩

theorem Iso.trans (e : Iso w X Y P Q) (v : Iso w Y Z U W) : Iso w X Z (P*U) (W*Q) :=
  ⟨e.toArrow.trans v.toArrow,e.src.comp e.toArrow v.src,v.dst.comp v.toArrow.symm e.dst⟩

end WilliamsSSE.Paper.Local
end
