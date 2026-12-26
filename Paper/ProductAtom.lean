import Paper.Leftover
import Paper.FibreWeights

/-! # Point probabilities in the honest first block and the ideal later blocks -/
set_option autoImplicit false
noncomputable section
namespace SSEID.Hill
open Game Binding Finset
open scoped Classical
variable {X Y U V J : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V] [Fintype J]
   {m n k d t : ℕ}

theorem hit_all (p : J → Prop) : hit (∀ j, p j) = ∏ j, hit (p j) := by
  by_cases h : ∀ j, p j
  · rw [hit_pos h]
    exact (prod_eq_one fun j _ => hit_pos (h j)).symm
  rw [hit_neg h]
  obtain ⟨j,r⟩ := not_forall.mp h
  exact (prod_eq_zero (mem_univ j) (hit_neg r)).symm

omit [Fintype Y] in
theorem product_atom [DecidableEq J] (v : J → X → Y) (x : J → X) :
    Atom (fun z j => v j (z j)) x = ∏ j, Atom (v j) (x j) := by
  have a (z : J → X) : hit ((fun j => v j (z j)) = fun j => v j (x j)) =
      ∏ j, hit (v j (z j) = v j (x j)) := by rw [funext_iff,hit_all]
  unfold Atom
  simp only [a]
  exact avg_factor (fun j y => hit (v j y = v j (x j)))

omit [Fintype Y] in
theorem tensor [DecidableEq J] (v : J → X → Y) (x : J → X) (w : J → ℕ)
    (p : ∀ j, Atom (v j) (x j) ≤ 1/(2:ℚ)^w j) (b : k ≤ ∑ j, w j) :
    Atom (fun z j => v j (z j)) x ≤ 1/(2:ℚ)^k := by
  rw [product_atom]
  have a := prod_le_prod (s:=univ) (f:=fun j => Atom (v j) (x j))
    (fun _ _ => avg_nonneg fun _ => (hit_bounds _).1) (fun j _ => p j)
  rw [prod_div_distrib,prod_const_one,prod_pow_eq_pow_sum] at a
  exact a.trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) b))

theorem first_atom (f : Vec n → Vec n) (x : Vec n) :
    Atom f x ≤ 1/(2:ℚ)^(first f x) := by
  rw [Atom,avg_value,← multiplicity_sum,vec_card,Nat.cast_pow,Nat.cast_ofNat,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast scale_upper f x

def ideal (f : Vec n → Vec n) (i : Fin (n+2)) (x : Vec n) (v b : B) : B :=
  if eligible f i.val x then b else v

theorem ideal_atom (f : Vec n → Vec n) (i : Fin (n+2)) (x : Vec n) (v b : B) :
    Atom (ideal f i x v) b ≤ 1/(2:ℚ)^(more f i x) := by
  unfold Atom ideal more
  by_cases a : eligible f i.val x
  · simp only [a,if_true,avg_self,pow_one]
    rw [ZMod.card,Nat.cast_ofNat]
  simp only [a,if_false,pow_zero,div_one]
  exact avg_bound fun _ => (hit_bounds _).2

end SSEID.Hill
end
