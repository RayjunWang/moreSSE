import Paper.FormsTrace

/-! # A numerical threshold uniform in the integral actions -/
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

def limit (s n g : ℕ) := bound s n g (inverseCap s g)
def box (s n g H : ℕ) := transition n (limit s n g) H

theorem limit_two (s n g : ℕ) : 2 ≤ limit s n g := by unfold limit bound;omega

theorem enough [FiniteDimensional ℚ V] (l : finrank ℚ V = n) (s g : ℕ) :
    Threshold V (work s g) (limit s n g) (limit s n g) := by
  constructor
  · exact_mod_cast limit_two s n g
  · positivity
  · exact_mod_cast show work s g ≤ limit s n g by unfold limit bound;omega
  · exact le_rfl
  · rw [l]
    exact_mod_cast show n ≤ limit s n g by unfold limit bound;omega

theorem order_splits [FiniteDimensional ℚ V] (l : finrank ℚ V = n)
    (t : Perfect E) (ρ : E →ₐ[ℚ] Endo V) (h : Integral Λ.toAddSubgroup y) (v : ProductBound y g) :
    Splits (marked y 1 ρ) (work s g) (limit s n g) := by
  let : FiniteDimensional ℚ E := Module.Finite.of_basis y
  obtain ⟨c,e⟩ := t.dual y
  have w : (∑ i, ∑ j, |weights y c i j|) ≤ (s:ℚ)*s*inverseCap s g := by
    simp only [Fintype.sum_option,weights,abs_zero,Finset.sum_const_zero,zero_add]
    calc
      _ ≤ ∑ _ : Fin s, ∑ _ : Fin s, (inverseCap s g:ℚ) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => dual_cap t h v e i j
      _ = _ := by simp [mul_assoc]
  apply (e.splitting t 1 ρ).splits (Nat.cast_nonneg _)
  · exact_mod_cast le_trans (by decide : 1 ≤ 2) (limit_two s n g)
  · rw [l]
    have q : (s*s*inverseCap s g)*(work s g*(3^n*work s g)) ≤ limit s n g :=
      Nat.le_add_left _ _
    exact (mul_le_mul_of_nonneg_right w (by positivity)).trans (by exact_mod_cast q)

theorem order_action (ρ : E →ₐ[ℚ] Endo V) (v : ProductBound y g) :
    Rules (marked y 1 ρ) (work s g) := by
  simpa only [Fintype.card_fin] using order_rules ρ v

end WilliamsSSE.Paper.Forms
end
