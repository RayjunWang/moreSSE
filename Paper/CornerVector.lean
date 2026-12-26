import Paper.CornerEstimate

/-! # Size of a corner element computed from the entries of an intertwiner -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order WilliamsSSE.Lattice Module Matrix
variable {E : Type} [Ring E] [Algebra ℚ E] {Λ : Subring E}
  {e f g x y z t : E} {n s d k : ℕ} {o : Basis (Fin s) ℚ E}
  {b : Basis (Fin n) ℚ (part e)} {c : Basis (Fin n) ℚ (part f)}
  {X Y : Forms.Tuple (Option (Fin s)) n} {P Q : Local.Mat n}
variable {a : Gauge (part e)} {r H N : ℕ}
variable {M R ℓ : ℕ}

theorem dot {f g : Fin n → ℚ} (p : ∀ i, |f i| ≤ (M:ℚ)) (q : ∀ i, |g i| ≤ (R:ℚ)) :
    |∑ i, f i*g i| ≤ ((n*(M*R):ℕ):ℚ) := by
  calc
    _ ≤ ∑ i, |f i*g i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, (M:ℚ)*R :=
      Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul (p i) (q i) (abs_nonneg _) (by positivity)
    _ = _ := by simp

theorem apply_base (u : BasisSize Λ o e b N) (p : Arrow e f x)
    (l : ∀ i j, |array b c p i j| ≤ (M:ℚ)) (i : Fin n) :
    |c.repr (act p (base u.fixed)) i| ≤ ((n*(Forms.cap n N*M):ℕ):ℚ) := by
  have e₀ := dot u.marked (l i)
  have t (v : part e) :
      c.repr (act p v) i = ∑ j, b.repr v j * array b c p i j := by
    calc
      _ = c.coord i (act p (∑ j, b.repr v j • b j)) := by rw [b.sum_repr];rfl
      _ = _ := by
        simp only [map_sum,map_smul,smul_eq_mul,array,LinearMap.toMatrix_apply]
        rfl
  rw [t]
  exact e₀

def cost (n N H M : ℕ) := n*((n*(Forms.cap n N*M))*H)

theorem element (u : BasisSize Λ o e b N) (v : BasisSize Λ o f c H)
    (p : Arrow e f x) (l : ∀ i j, |array b c p i j| ≤ (M:ℚ)) :
    limited o (cost n N H M) x := by
  let w := act p (base u.fixed)
  have eq : w.val = x := p.src
  intro i
  have d := dot (apply_base u p l) (fun j => v.entries j i)
  have t : o.repr x i = ∑ j, c.repr w j * o.repr (c j).val i := by
    calc
      _ = o.coord i (∑ j, c.repr w j • c j).val := by rw [c.sum_repr,eq];rfl
      _ = _ := by
        rw [Submodule.coe_sum]
        simp only [SetLike.val_smul,map_sum,map_smul,smul_eq_mul]
        rfl
  rw [t]
  exact d

end WilliamsSSE.Paper.Corner
end
