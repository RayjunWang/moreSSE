import Paper.SharpDegree

/-! # A finite grid sufficient for the signed interpolation formula -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Sharp
open Williams.PositiveDelay WilliamsSSE.Signed WilliamsSSE.Orders WilliamsSSE.Periods
open WilliamsSSE.Patterns WilliamsSSE.Orbits Matrix Finset
open scoped Fin.CommRing Fin.NatCast Classical
variable {m n d : ℕ} {P : Mat m n} {Q : Mat n m}
open WilliamsSSE.LocalTest WilliamsSSE.Differences Williams.StationaryTriangles
open LowPeriods
variable {j L h k : ℕ}
variable {I : Type} [DecidableEq I]

theorem samples_needed {G : Type} [AddCommGroup G] (k n : ℕ)
    {f g : ℕ → G} (h : ∀ i, i ≤ n+k → f i = g i) :
    (delta^[k] f) n = (delta^[k] g) n := by
  induction k generalizing n with
  | zero => exact h n (by omega)
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',delta,delta,
      ih (n+1) (fun i p => h i (by omega)),ih n (fun i p => h i (by omega))]

theorem grid {F G : (I → ℕ) → Fin (j+1)}
    (b : ∀ v, (∀ i, v i ≤ j+1) → F v = G v)
    (x : I → ℤ) (l : List I) (v : I → ℕ) (h : ∀ i, v i ≤ j+1) :
    series j F x l v = series j G x l v := by
  induction l generalizing v with
  | nil => exact b v h
  | cons i l ih =>
    rw [series,series]
    apply sum_congr rfl;intro k hk
    apply congrArg (fun y : Fin (j+1) => Ring.choose (x i) k • y)
    apply samples_needed k 0
    intro t ht
    apply ih
    intro u
    by_cases e : u=i
    · rw [e,Function.update_self]
      have := mem_range.mp hk
      omega
    rw [Function.update_of_ne e]
    exact h u

def evaluate [Fintype I] (j : ℕ) (F : (I → ℕ) → Fin (j+1)) (x : I → ℤ) :=
  series j F x univ.toList (fun _ => 0)

theorem at_natural [Fintype I] {F : (I → ℕ) → Fin (j+1)} (a : Separate j F) (x : I → ℕ) :
    evaluate j F (fun i => x i) = F x :=
  series_eval a _ (nodup_toList _) x _ (by simp)

end WilliamsSSE.Paper.Sharp
end
