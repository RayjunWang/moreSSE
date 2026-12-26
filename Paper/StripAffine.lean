import Paper.StripLimit
import Paper.LinearForm

/-! # Affine arithmetic in the two-block triangular algebra -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Strip
open LinearSets Matrix Finset WilliamsSSE.Paper.Words
open WilliamsSSE.Signed (Mat)
variable {I M : Type} [AddCommMonoid M] {f : I → Prop}
  {X Y : Rect I I} {m n r k c : ℕ} {A : Mat m m} {B : Mat n n} {U : Mat m n} {V : Mat n m}


def Strict (f : I → Prop) (X : Rect I I) := ∀ ⦃i j⦄, 0 < X i j → Cross f i j

theorem Strict.plus (u : Strict f X) (v : Strict f Y) : Strict f (X+Y) := by
  intro i j e
  rw [Matrix.add_apply] at e
  by_cases b : 0 < X i j
  · exact u b
  exact v (i:=i) (j:=j) (by omega)

variable [Fintype I]

theorem Ordered.mul (u : Ordered f X) (v : Ordered f Y) : Ordered f (X*Y) := by
  intro i j e a
  obtain ⟨_,g,h⟩ := pos_mul.mp e
  exact v h (u g a)

theorem Strict.mul (u : Strict f X) (v : Ordered f Y) : Strict f (X*Y) := by
  intro i j e
  obtain ⟨_,g,h⟩ := pos_mul.mp e
  exact ⟨(u g).1,v h (u g).2⟩

theorem Ordered.strict (u : Ordered f X) (v : Strict f Y) : Strict f (X*Y) := by
  intro i j e
  obtain ⟨_,g,h⟩ := pos_mul.mp e
  exact ⟨fun t => (v h).1 (u g t),(v h).2⟩

theorem Strict.zero (u : Strict f X) (v : Strict f Y) : X*Y = 0 := by
  ext i j
  apply Nat.eq_zero_of_not_pos
  intro h
  obtain ⟨_,g,a⟩ := pos_mul.mp h
  exact (v a).1 (u g).2

structure Arrow (f : I → Prop) (M : Type) [AddCommMonoid M]
    extends Form M (Rect I I) where
  base_ok : Ordered f base
  dir_ok : ∀ x, Strict f (dir x)

namespace Arrow
variable (u v : Arrow f M)

def mul : Arrow f M where
  base := u.base * v.base
  dir := {
    toFun := fun x => u.dir x * v.base + u.base * v.dir x
    map_zero' := by simp
    map_add' := by
      intro x y
      simp only [map_add,Matrix.mul_add,Matrix.add_mul]
      ac_rfl
  }
  base_ok := u.base_ok.mul v.base_ok
  dir_ok x := ((u.dir_ok x).mul v.base_ok).plus (u.base_ok.strict (v.dir_ok x))

theorem mul_eval (x : M) :
    (u.mul v).eval x = u.eval x * v.eval x := by
  change u.base * v.base + (u.dir x * v.base + u.base * v.dir x) =
    (u.base + u.dir x) * (v.base + v.dir x)
  rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,(u.dir_ok x).zero (v.dir_ok x),add_zero]
  ac_rfl

variable [DecidableEq I]

def unit (f : I → Prop) (M : Type) [AddCommMonoid M] : Arrow f M where
  base := 1
  dir := 0
  base_ok := by
    intro i j z b
    by_cases x : i = j
    · exact x ▸ b
    simp [x] at z
  dir_ok := by intro x i j t;simp at t

def power (u : Arrow f M) : ℕ → Arrow f M
  | 0 => unit f M
  | j+1 => (power u j).mul u

theorem power_eval (x : M) (k : ℕ) :
    (u.power k).eval x = u.eval x ^ k := by
  induction k with
  | zero => simp [power,Form.eval,unit]
  | succ j ih => rw [power,mul_eval,ih,pow_succ]

end Arrow

end WilliamsSSE.Paper.Strip
