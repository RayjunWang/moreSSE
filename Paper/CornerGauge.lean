import Paper.CornerSearch

/-! # A coordinate bound for principal summands before localization -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order WilliamsSSE.Lattice Module Matrix
variable {E : Type} [Ring E] [Algebra ℚ E] {Λ : Subring E}
  {e f g x y z t : E} {n s d k : ℕ} {o : Basis (Fin s) ℚ E}
  {b : Basis (Fin n) ℚ (part e)} {c : Basis (Fin n) ℚ (part f)}
  {X Y : Forms.Tuple (Option (Fin s)) n} {P Q : Local.Mat n}
variable {a : Gauge (part e)} {r H N : ℕ}

def observe (o : Basis (Fin s) ℚ E) (e : E) (i : Fin s) : Dual ℚ (part e) :=
  (o.coord i).comp (part e).subtype

theorem peak_exists (o : Basis (Fin s) ℚ E) (e : E) : ∃ a, Peak a (observe o e) := by
  apply peak
  intro x h
  apply Subtype.ext
  apply o.repr.injective
  ext i
  exact (show o.repr x.val i=0 from h i).trans (by simp)

theorem expand (o : Basis (Fin s) ℚ E) (a x : E) (j : Fin s) :
    o.repr (a*x) j = ∑ i, o.repr x i * o.repr (a*o i) j := by
  calc
    _ = o.coord j (a * ∑ i, o.repr x i • o i) := by rw [o.sum_repr];rfl
    _ = _ := by simp only [Finset.mul_sum,mul_smul_comm,map_sum,map_smul,smul_eq_mul];rfl

theorem action (p : Forms.ProductBound o r) (q : Peak a (observe o e))
    (i : Fin s) (u : part e) :
    a (rep e (o i) u) ≤ (Forms.work s r:ℚ)*a u := by
  have v (j : Fin s) : |o.repr u.val j| ≤ a u := q.bound _ _
  apply q.le (mul_nonneg (by positivity) (a.nonneg _))
  intro j
  change |o.repr (o i*u.val) j| ≤ _
  rw [expand]
  calc
    _ ≤ ∑ k, |o.repr u.val k * o.repr (o i*o k) j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin s, a u * (r:ℚ) := Finset.sum_le_sum fun k _ => by
      rw [abs_mul]
      exact mul_le_mul (v k) (p i k j) (abs_nonneg _) (a.nonneg _)
    _ = (s:ℚ)*r*a u := by simp;ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by simp [Forms.work]) (a.nonneg _)

theorem regular (p : Forms.ProductBound o r) (q : Peak a (observe o e))
    (h : Forms.Integral Λ.toAddSubgroup o) :
    Regular (grid Λ e) (ops o 1 e) (Forms.work s r) a := by
  have t := q.regular (L:=grid Λ e) fun v m i => h.2 v.val m i
  refine ⟨t.minimum,?_⟩
  rintro (_|i) v
  · change a (rep e 1 v) ≤ _
    rw [map_one,Module.End.one_apply]
    exact le_mul_of_one_le_left (a.nonneg _) (by exact_mod_cast
      (show 1 ≤ Forms.work s r from Nat.le_add_right ..))
  exact action p q i v

end WilliamsSSE.Paper.Corner
end
