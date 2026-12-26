import Paper.OrbitControl
import Paper.OrbitGap
import Paper.OrbitCayley

/-! # Separating small and large normalized eigenvalues -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Matrix Finset
variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
  {d k m n r i j : ℕ} {a b z : ℂ}
  {V W : Matrix I I ℂ} {M P : Matrix I I ℤ}
  {x y : I → ℂ} {u v : J → ℂ}
variable {N B : ℕ} {l r' : List ℂ} {f : ℕ → ℝ}

theorem split_list (t : List ℂ) (m : ℕ)
    (h : ∀ b ∈ t, ‖b‖ < 1 → (m:ℝ)*‖b‖ ≤ m-2) :
    ∃ l r, List.Perm t (l++r) ∧ Small m l ∧ Large r := by
  induction t with
  | nil => exact ⟨[],[],.refl _,by simp [Small],by simp [Large]⟩
  | cons a t ih =>
    obtain ⟨l,r,w,p,q⟩ := ih (fun b e => h b (List.mem_cons_of_mem _ e))
    rcases lt_or_ge ‖a‖ 1 with u|u
    · refine ⟨a::l,r,.cons a w,?_,q⟩
      intro b e
      rcases List.mem_cons.mp e with rfl|j
      · exact h _ List.mem_cons_self u
      exact p _ j
    refine ⟨l,a::r,(w.cons a).trans List.perm_middle.symm,p,?_⟩
    intro b e
    rcases List.mem_cons.mp e with rfl|j
    · exact u
    exact q _ j

theorem delta_killed (p : Kills l (complexify f)) : Kills l (diff f) := by
  have w : diff f = factor 1 (complexify f) := by
    funext i
    rw [difference,factor,one_mul]
  intro i
  rw [w,front,factor,p _,p _,mul_zero,sub_zero]

theorem normalized_root [DecidableEq I] (h : Height M m)
    (t : b ∈ normalized a (eigenlist (liftInt M))) :
    ∃ z, ∃ x : I → ℂ, x ≠ 0 ∧ Rep x z m ∧ b = z/a := by
  obtain ⟨z,hz,e⟩ := List.mem_map.mp t
  obtain ⟨x,p,q⟩ := root_iff.mp hz
  exact ⟨z,x,p,⟨M,h,q⟩,e.symm⟩

theorem split_spectrum [DecidableEq I] (h : Height M m) (w : Rep u a m)
    (s : u ≠ 0) (v : 1 ≤ ‖a‖) (t : smallCost (Fintype.card J) (Fintype.card I) m ≤ n)
    (r : radius (Fintype.card I) m ≤ n) :
    ∃ l b, (l++b).length = Fintype.card I ∧ Small n l ∧ Large b ∧
      (∀ z ∈ b, ‖z‖ ≤ n) ∧ List.Perm (normalized a (eigenlist (liftInt M))) (l++b) := by
  have p : 0 < ‖a‖ := zero_lt_one.trans_le v
  have e (b : ℂ) (f : b ∈ normalized a (eigenlist (liftInt M))) (j : ‖b‖ < 1) :
      (n:ℝ)*‖b‖ ≤ n-2 := by
    obtain ⟨z,x,u',q,rfl⟩ := normalized_root h f
    rw [norm_div,div_lt_one p] at j
    exact w.contract q s u' j t
  obtain ⟨l,b,σ,i,j⟩ := split_list _ _ e
  refine ⟨l,b,?_,i,j,?_,σ⟩
  · rw [← σ.length_eq,normalized,List.length_map,degree]
  intro z g
  obtain ⟨a',x,u',q,rfl⟩ := normalized_root h
    (σ.mem_iff.mpr (List.mem_append.mpr (Or.inr g)))
  rw [norm_div]
  exact (div_le_self (norm_nonneg _) v).trans ((q.high u').trans (Nat.cast_le.mpr r))

end WilliamsSSE.Paper.Orbit
end
