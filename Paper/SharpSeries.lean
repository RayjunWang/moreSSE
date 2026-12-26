import Paper.SharpSigned

/-! # Tensor interpolation by finite differences in one entry at a time -/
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

def series (j : ℕ) (F : (I → ℕ) → Fin (j+1)) (x : I → ℤ) :
    List I → (I → ℕ) → Fin (j+1)
  | [], v => F v
  | i :: l, v =>
      ∑ k ∈ range (j+2), Ring.choose (x i) k •
        (delta^[k] fun n => series j F x l (Function.update v i n)) 0

theorem series_congr (F : (I → ℕ) → Fin (j+1)) {x y : I → ℤ}
    (a : Sufficient (j+1) L) (e : ∀ i, x i ≡ y i [ZMOD L]) (l : List I) (v : I → ℕ) :
    series j F x l v = series j F y l v := by
  induction l generalizing v with
  | nil => rfl
  | cons i l ih =>
    rw [series,series]
    apply sum_congr rfl;intro k hk
    simp only [ih]
    exact choose_scale a (Nat.le_of_lt_succ (mem_range.mp hk)) (e i) _

def Separate (j : ℕ) (F : (I → ℕ) → Fin (j+1)) :=
  ∀ v i, Small (j+2) (fun n => F (Function.update v i n))

theorem series_eval {F : (I → ℕ) → Fin (j+1)} (a : Separate j F)
    (l : List I) (nd : l.Nodup) (x v : I → ℕ) (h : ∀ i, i ∉ l → v i=x i) :
    series j F (fun i => x i) l v = F x := by
  induction l generalizing x v with
  | nil =>
    have e : v=x := funext fun i => h i (by simp)
    rw [series,e]
  | cons i l ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp nd
    have forget (x y : I → ℤ) (e : ∀ t ∈ l, x t=y t) (w : I → ℕ) :
        series j F x l w = series j F y l w := by
      clear ih hn hi h nd
      induction l generalizing w with
      | nil => rfl
      | cons u l ih =>
        rw [series,series,e u (by simp)]
        simp only [ih (fun t ht => e t (List.mem_cons_of_mem _ ht))]
    have step (n : ℕ) : series j F (fun i => x i) l (Function.update v i n) =
        F (Function.update x i n) := by
      rw [forget _ (fun t => (Function.update x i n t:ℤ)) (fun t ht => by
        rw [Function.update_of_ne (show t ≠ i from fun eq => hi (eq ▸ ht))])]
      refine ih hn _ _ ?_
      intro t ht
      by_cases e : t=i
      · simp [e]
      rw [Function.update_of_ne e,Function.update_of_ne e]
      exact h _ (by simp [e,ht])
    rw [series]
    simp only [step]
    rw [truncate _ (a x i),Function.update_eq_self]

end WilliamsSSE.Paper.Sharp
end
