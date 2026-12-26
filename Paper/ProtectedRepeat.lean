import Paper.ProtectedEscape

/-! # Recovery from equal short windows, including overlaps across the end -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Protected
open Williams Williams.Components Signed Periods Streams
open Matrix Function Finset
open Classical
variable {m n p d b k a i j r s w L u t : ℕ}
variable {A : Mat m m} {v : ℕ} {x y z : Seq m}
open Williams.Restriction.Windows (Same Repeats)

theorem repeats (h : IsPeriodicPt shift d x) : Repeats d x := by
  intro n
  exact (Streams.iterate x d n).symm.trans (congrFun h n)

/-- A window of length 2w covers an ordinary interval of length w
even if its circular address wraps around. -/
theorem linear (t : Fin d) (h : w ≤ d) : ∃ L v a : ℕ,
    L+w ≤ d ∧ v ≤ w ∧ t.val+v = L+a*d := by
  by_cases e : t.val+w ≤ d
  · exact ⟨t.val,0,0,e,Nat.zero_le _,by simp⟩
  exact ⟨0,d-t.val,1,by omega,by omega,by rw [one_mul];omega⟩

theorem period_copy (h : IsPeriodicPt shift d x) (n a : ℕ) :
    x (n+a*d) = x n := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul,← add_assoc,repeats h,ih]

def Echo (d t u s : ℕ) (x : Seq m) : Prop :=
  ∀ i < s, x (t+i) = x (t+i+d-u)

theorem segment (e : t+v = L+a*d) (r : v ≤ w)
    (h : IsPeriodicPt shift d x) (b : Echo d t u (2*w) x) (f : u ≤ d)
    (i : ℕ) (l : L ≤ i) (z : i < L+w) : x i = x (i+d-u) := by
  have q := b (v+(i-L)) (by omega)
  rw [show t+(v+(i-L))=i+a*d by omega,
    show i+a*d+d-u=i+d-u+a*d by omega,period_copy h,period_copy h] at q
  exact q

theorem duplicate (e : t+v = L+a*d) (r : v ≤ w)
    (h : IsPeriodicPt shift d x) (g : IsPeriodicPt shift d y)
    (b : Same (2*w) (shift^[t] x) z) (c : Same (2*w) (shift^[t] y) z)
    (i : ℕ) (l : L ≤ i) (q : i < L+w) : x i = y i := by
  have a₁ := (b (v+(i-L)) (by omega)).trans (c _ (by omega)).symm
  rw [Streams.iterate,Streams.iterate,show v+(i-L)+t=i+a*d by omega,
    period_copy h,period_copy g] at a₁
  exact a₁

theorem forced (e : t+v = L+a*d) (r : v ≤ w)
    (h : IsPeriodicPt shift d x) (g : IsPeriodicPt shift d y)
    (b : Echo d t u (2*w) x) (c : Echo d t u (2*w) y) (f : 0<u) (q : u+w ≤ d)
    (o : ∀ i < d, i < L ∨ L+w ≤ i → x i = y i) :
    ∀ i < d, x i = y i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    by_cases m : i < L ∨ L+w ≤ i
    · exact o i hi m
    rw [segment e r h b (by omega) i (by omega) (by omega),
      segment e r g c (by omega) i (by omega) (by omega)]
    by_cases p : u ≤ i
    · rw [show i+d-u=i-u+d by omega,repeats h,repeats g]
      exact ih _ (by omega) (by omega)
    exact o _ (by omega) (.inr (by omega))

end WilliamsSSE.Paper.Protected
end
