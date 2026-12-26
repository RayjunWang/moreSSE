import Paper.OrbitMonic

/-! # A least recurrence has an invertible leading Hankel matrix -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Finset
variable {l r : List ℂ} {a b : ℂ} {x y : Seq} {i j k n m d N R : ℕ}
  {A B C D K α : ℝ}

open Matrix
variable {c v u : Col k}

theorem Recurs.unique (p : Recurs x c) (q : Recurs y c) (e : ∀ i < k, x i = y i) :
    x = y := by
  funext i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases s : i < k
    · exact e _ s
    obtain ⟨j,t⟩ := Nat.exists_eq_add_of_le (le_of_not_gt s)
    rw [show i = j+k by omega,p,q,combo,combo]
    exact sum_congr rfl fun l _ => by rw [ih (j+l.val) (by omega)]

theorem recurs_zero (c : Col k) : Recurs 0 c := by
  intro i
  simp [combo]

theorem Recurs.combine (p : Recurs x c) (w : Col n) : Recurs (combo x w) c := by
  intro i
  unfold combo
  simp only [sum_mul]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun a : Fin k => fun b : Fin n =>
    x (i+a.val+b.val)*w b*c a)]
  apply sum_congr rfl
  intro j _
  rw [show i+k+j.val=i+j.val+k by omega,p,combo,sum_mul]
  exact sum_congr rfl fun a _ => by rw [show i+j.val+a.val=i+a.val+j.val by omega]; ring

def hankel (x : Seq) (k : ℕ) : Matrix (Fin k) (Fin k) ℂ := of fun i j => x (i.val+j.val)

theorem hankel_vec (x : Seq) (v : Col k) (i : Fin k) :
    (hankel x k *ᵥ v) i = combo x v i.val := rfl

structure Least (x : Seq) (c : Col k) : Prop where
  recurrence : Recurs x c
  minimal : ∀ j < k, ¬ Order x j

theorem Kills.least (p : Kills l x) : ∃ k ≤ l.length, ∃ c : Col k, Least x c := by
  classical
  have t : ∃ k, Order x k := ⟨l.length,p.order⟩
  obtain ⟨v,e⟩ := Nat.find_spec t
  exact ⟨Nat.find t,Nat.find_min' t p.order,v,e,fun _ a => Nat.find_min t a⟩

theorem Least.injective (p : Least x c) : Function.Injective (hankel x k).mulVec := by
  intro u v e
  by_contra b
  have w : combo x (u-v) = 0 := by
    refine (p.recurrence.combine _).unique (recurs_zero c) ?_
    intro i hi
    rw [sub,Pi.zero_apply,sub_eq_zero]
    exact congrFun e ⟨i,hi⟩
  obtain ⟨j,t,s⟩ := smaller (v:=u-v) (by rw [w];intro i;rfl) (sub_ne_zero.mpr b)
  exact p.minimal j t s

theorem Least.det (p : Least x c) : (hankel x k).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp (mulVec_injective_iff_isUnit.mp p.injective)).ne_zero

end WilliamsSSE.Paper.Orbit
end
