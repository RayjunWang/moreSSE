import Paper.OrbitStride

/-! # Sums of absolute values over intervals -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Finset
variable {l r : List ℂ} {a b : ℂ} {x y : Seq} {i j k n m d N R : ℕ}
  {A B C D K α : ℝ}

def mass (x : Seq) (i n : ℕ) := ∑ j ∈ range n, ‖x (i+j)‖

theorem nonneg (x : Seq) (i n : ℕ) : 0 ≤ mass x i n := sum_nonneg fun _ _ => norm_nonneg _

theorem add (x : Seq) (i n m : ℕ) :
    mass x i (n+m) = mass x i n + mass x (i+n) m := by
  simp only [mass,sum_range_add,add_assoc]

@[simp] theorem empty (x : Seq) (i : ℕ) : mass x i 0 = 0 := by simp [mass]
@[simp] theorem single (x : Seq) (i : ℕ) : mass x i 1 = ‖x i‖ := by simp [mass]

theorem first (x : Seq) (i n : ℕ) :
    mass x i (n+1) = ‖x i‖ + mass x (i+1) n := by rw [add_comm n,add,single]

theorem last (x : Seq) (i n : ℕ) :
    mass x i (n+1) = mass x i n + ‖x (i+n)‖ := by rw [add,single]

theorem mono (x : Seq) (p : i ≤ j) (t : j+m ≤ i+n) : mass x j m ≤ mass x i n := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le p
  have w : l+m ≤ n := by omega
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le w
  rw [add x i (l+m),add x i l]
  exact (le_add_of_nonneg_left (nonneg ..)).trans (le_add_of_nonneg_right (nonneg ..))

theorem cover (x : Seq) (p : i ≤ j) (t : j < i+n) : ‖x j‖ ≤ mass x i n := by
  simpa only [single] using mono (m:=1) x p t

theorem window (x : Seq) {f : ℕ → ℕ} (l : ∀ i < m, N ≤ f i)
    (h : ∀ i < m, f i < N+n) (w : Function.Injective f) :
    (∑ i ∈ range m, ‖x (f i)‖) ≤ mass x N n := by
  let g (i : ℕ) := f i - N
  have a : Set.InjOn g (↑(range m)) := by
    intro i hi j hj e
    have s := l i (mem_range.mp hi)
    have t := l j (mem_range.mp hj)
    unfold g at e
    exact w (by omega)
  have q : (range m).image g ⊆ range n := by
    intro i hi
    obtain ⟨i,p,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (by have := h i (mem_range.mp p);have := l i (mem_range.mp p);unfold g;omega)
  calc
    _ = ∑ i ∈ (range m).image g, ‖x (N+i)‖ := by
      rw [sum_image a]
      apply sum_congr rfl
      intro i hi
      rw [show N+g i=f i from Nat.add_sub_of_le (l _ (mem_range.mp hi))]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg q (fun _ _ _ => norm_nonneg _)

end WilliamsSSE.Paper.Orbit
end
