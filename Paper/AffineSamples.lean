import Paper.FiniteAverages

/-! # Exact pairwise sampling for the inner product lemma -/
set_option autoImplicit false
noncomputable section
namespace SSEID.Hill
open Game Binding Finset
open scoped Classical
variable {X Y U V J : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V] [Fintype J]
   {m n k d t : ℕ}

abbrev Table (n k : ℕ) := Vec (n+k-1) × Vec n

def row (s : Table n k) (z : Vec k) : Vec n := s.2 + toe s.1 z

theorem one_row (z : Vec k) (f : Vec n → ℚ) :
    avg (fun s : Table n k => f (row s z)) = avg f := by
  rw [avg_pair]
  simp only [row,avg_shift,avg_const]

theorem fixed_pair (a b : Vec n) (f : Vec n → Vec n → ℚ) :
    avg (fun r => f (r + a) (r + b)) = avg (fun r => f r (r + (b-a))) := by
  have q := avg_shift a (fun r => f r (r + (b-a)))
  simpa only [add_assoc,add_sub_cancel] using q

theorem two_rows {z w : Vec k} (h : z ≠ w) (f : Vec n → Vec n → ℚ) :
    avg (fun s : Table n k => f (row s z) (row s w)) = avg (fun x => avg (f x)) := by
  rw [avg_pair]
  simp only [row,fixed_pair,← toe_sub]
  rw [toe_uniform (w-z) (sub_ne_zero.mpr h.symm) (fun r => avg fun x => f x (x+r)), avg_swap]
  apply avg_congr
  intro x
  simp only [add_comm x,avg_shift]

theorem sample_square (f : Vec n → ℚ) (h : avg f = 0) (a : ∀ x, f x ^ 2 ≤ 1) :
    avg (fun s : Table n k => (avg (fun z => f (row s z))) ^ 2) ≤
      1 / (2:ℚ)^k := by
  have eq (g : Vec k → ℚ) : (avg g)^2 = avg (fun z => avg (fun w => g z * g w)) := by
    rw [sq,avg_product]
  simp only [eq]
  rw [avg_swap]
  apply avg_bound
  intro z
  rw [avg_swap]
  calc
    _ ≤ avg (fun w => hit (w=z)) := by
      apply avg_le
      intro w
      by_cases e : w=z
      · subst w
        rw [hit_pos rfl]
        exact avg_bound (fun s => by rw [← sq]; exact a _)
      · rw [hit_neg e]
        have v := two_rows (Ne.symm e) (fun x y => f x * f y)
        rw [avg_product,h,zero_mul] at v
        exact le_of_eq v
    _ = _ := by rw [avg_self,vec_card,Nat.cast_pow,Nat.cast_ofNat]

theorem sample_bound (g : Vec n → ℚ) (b : test g) (k : ℕ) :
    avg (fun s : Table n k => (avg (fun z => g (row s z)) - avg g)^2) ≤
      1 / (2:ℚ)^k := by
  have r (x : Vec n) : (g x - avg g)^2 ≤ 1 := by
    have hx := b x
    have hy := avg_range b
    nlinarith
  simpa only [avg_sub,avg_const] using
    (sample_square (k:=k) (fun x => g x - avg g) (avg_zero_mean g) r)

end SSEID.Hill
end
