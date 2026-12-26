import Paper.FormsOrder

/-! # An integral trace estimate obtained without inverting a Gram matrix -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Forms
open Module WilliamsSSE.Lattice
variable {V ι : Type} [AddCommGroup V] [Module ℚ V]
  {L : AddSubgroup V} {T : ι → Endo V} {a : Gauge V}
  {C B R : ℚ} {H n : ℕ} {b : Basis (Fin n) ℚ V} {i : Fin n}
  {v w : V}
variable {d e : Basis (Fin n) ℚ V} {A U : Matrix (Fin n) (Fin n) ℤ}
  {F G : Endo V}
open Matrix
variable {N K : ℕ} {c : Gauge V}
open WilliamsSSE.Order
variable {E : Type} [Ring E] [Algebra ℚ E] [Fintype ι]
  {o : Basis ι ℚ E} {q : ι → E} {g d₀ : ℕ}
variable {s : ℕ} {y : Basis (Fin s) ℚ E} {c : Fin s → E} {Λ : Subring E}

def trCap (s g : ℕ) := s*(s*(g*g))
def inverseCap (s g : ℕ) := amp s (trCap s g)

theorem trace_integer (v : Integral Λ.toAddSubgroup y) {x : E} (u : x ∈ Λ) :
    ∃ z : ℤ, regular E x = z := by
  choose z h using fun i => v.2 _ (Λ.mul_mem u (v.1 i)) i
  exact ⟨∑ i, z i,by rw [trace_sum y,Int.cast_sum];simp_rw [h]⟩

theorem three (v : ProductBound y g) (i j l k : Fin s) :
    |y.repr (y i*y j*y l) k| ≤ (s:ℚ)*(g*g) := by
  have a : (y.coord k) (y i*y j*y l) =
      ∑ t, y.repr (y i*y j) t * (y.coord k) (y t*y l) := by
    conv => lhs; rw [← y.sum_repr (y i*y j)]
    simp only [Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul]
  change |(y.coord k) _| ≤ _
  rw [a]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Fin s, (g:ℚ)*g := by
      refine Finset.sum_le_sum fun t _ => ?_
      rw [abs_mul]
      exact mul_le_mul (v i j t) (v t l k) (abs_nonneg _) (by positivity)
    _ = _ := by simp

theorem trace_cap (v : ProductBound y g) (i j : Fin s) :
    |regular E (y i*y j)| ≤ (trCap s g:ℚ) := by
  rw [trace_sum y]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum fun k _ => three v i j k k).trans
  simp [trCap]

theorem dual_cap (t : Perfect E) (h : Integral Λ.toAddSubgroup y) (v : ProductBound y g)
    (z : DualPair y c) : DualBound y c (inverseCap s g) := by
  let f : Fin s → Dual ℚ E := fun j => (regular E).comp (LinearMap.mulRight ℚ (y j))
  obtain ⟨a,w⟩ := peak (f:=f) fun x k => t x (test_basis x y (regular E) k)
  have r := w.regular (L:=Λ.toAddSubgroup) fun _ u k => trace_integer h (Λ.mul_mem u (h.1 k))
  have b : SmallBasis Λ.toAddSubgroup a (trCap s g) y :=
    ⟨h.1,fun i => w.le (Nat.cast_nonneg _) (trace_cap v i)⟩
  intro i j
  have q : a (c i) ≤ 1 := by
    apply w.le zero_le_one
    intro l
    change |regular E (c i*y l)| ≤ _
    rw [z i _,y.repr_self,Finsupp.single_apply]
    split <;> simp
  exact (coordinates b r (c i) j).trans ((mul_le_mul_of_nonneg_left q
    (Nat.cast_nonneg _)).trans (mul_one _).le)

end WilliamsSSE.Paper.Forms
end
