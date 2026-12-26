import Paper.OrbitSplit

/-! # The scalar decision and delay theorem for an integer linear orbit -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Matrix Finset
variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
  {d k m n r i j : ℕ} {a b z : ℂ}
  {V W : Matrix I I ℂ} {M P : Matrix I I ℤ}
  {x y : I → ℂ} {u v : J → ℂ}
variable [DecidableEq I] {N B : ℕ} {f : ℕ → ℝ}

def scalarCost (e d m B : ℕ) := recordedCost e d B + smallCost e d m + radius d m

theorem data (h : Height M m) (p : Recorded f (Fintype.card I) u z B)
    (w : Rep u a m) (v : 1 ≤ ‖a‖)
    (e : complexify f = observed a (liftInt M) x y)
    (g : scalarCost (Fintype.card J) (Fintype.card I) m B ≤ n) :
    ∃ l r, (l++r).length = Fintype.card I ∧ Controlled f l r n (Fintype.card I) := by
  classical
  unfold scalarCost at g
  obtain ⟨l,r,t,s,j,r',σ⟩ := split_spectrum h w p.line v (n:=n) (by omega) (by omega)
  refine ⟨l,r,t,p.control t.le (by omega) s j r' (delta_killed ?_)⟩
  intro i
  rw [e,← perm σ]
  exact cayley a (liftInt M) x y i

theorem observation (h : Height M m) (p : Recorded f (Fintype.card I) u z B)
    (w : Rep u a m) (v : 1 ≤ ‖a‖)
    (e : complexify f = observed a (liftInt M) x y)
    (g : scalarCost (Fintype.card J) (Fintype.card I) m B ≤ n)
    (t : Rising f N) :
    (inspect f (Fintype.card I) ↔ ∃ j ≥ N, 0 < f j) ∧
    (inspect f (Fintype.card I) →
      ∃ j, N ≤ j ∧ j ≤ waiting n (Fintype.card I)*(N+1) ∧ margin n ≤ f j) := by
  obtain ⟨l,r,q,d⟩ := data h p w v e g
  have a := inspect_iff d.mreal d.small d.large (by positivity) d.seed d.stops t
  have b := d.delay t
  rw [q] at a b
  exact ⟨a,b⟩

end WilliamsSSE.Paper.Orbit
end
