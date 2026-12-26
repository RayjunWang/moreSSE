import Paper.OrbitAverage

/-! # A linear delay in the onset of monotonicity, for growing differences -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Finset
variable {l r : List ℂ} {a b : ℂ} {x y : Seq} {i j k n m d N R : ℕ}
  {A B C D K α : ℝ}

variable {f : ℕ → ℝ}

def Persistent (x : Seq) (d : ℕ) (B : ℝ) := ∀ i, 1 ≤ B * mass x i d

theorem Persistent.repeat (p : Persistent x d B) (i n : ℕ) :
    n ≤ B * mass x i (n*d) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,add,mul_add,Nat.cast_succ]
    exact add_le_add ih (p _)

def spanCost (l r c d j : ℕ) := 1+r*(1+c)+l+j*d

theorem growing (h : 2 ≤ K) (p : Small K l) (s : Large r)
    (q : 0 ≤ A) (g : Seed (diff f) l.length A) (e : Kills (l++r) (diff f))
    (t : Rising f N) (v : Persistent (diff f) d B) (b : 0 < B)
    (k' : 0 < k) (w : spacing K l r ≤ k)
    (z : B * (2*(|f 0|+toll K l.length*A+1)) ≤ j) :
    ∃ m, N ≤ m ∧ m ≤ spanCost l.length r.length k d j * (N+1) ∧ 1 ≤ f m := by
  let R := (N+1)*k
  let m := horizon r.length N R + l.length + j*d
  have nr : 0 < R := Nat.mul_pos (Nat.succ_pos _) k'
  have ur : ↑N * spacing K l r ≤ (R:ℝ) := by
    rw [show R=(N+1)*k by rfl,Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left w (by positivity)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) (by positivity))
  have bound : N + m ≤ spanCost l.length r.length k d j * (N+1) := by
    unfold m horizon R spanCost
    have a : 0 ≤ N*j*d + N*l.length + r.length := Nat.zero_le _
    nlinarith only [a]
  refine ⟨N+m,by omega,bound,crossing h p s q g e t nr ur (by unfold m; omega) ?_⟩
  have a := le_of_mul_le_mul_left (z.trans (v.repeat N j)) b
  exact a.trans (mono _ le_rfl (by unfold m; omega))

end WilliamsSSE.Paper.Orbit
end
