import Paper.ConeInduction

/-! # A computable bound for nonnegative integer solutions -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Cone
open Finset
open scoped Classical
variable {I J K : Type} [Fintype I] {n m b c k d : ℕ}
  {x y z : I → ℕ} {w : I → ℤ}

/-- One additional row in dimension at most m, previous bound c,
    absolute coefficient bound b. -/
def next (m b c : ℕ) :=
  let n := (c+1)^m
  n * (singleCap n (m*(b*c)) * c)

theorem adjoin {s : Finset (I → ℤ)} (p : Bound w b) (q : Fintype.card I ≤ m)
    (a : Made (solves s) c x) (e : value w x = 0) :
    Made (solves (insert w s)) (next m b c) x := by
  obtain ⟨u,rfl⟩ := a
  let J := Piece (solves s) c
  let v : J → I → ℕ := read
  let g := fun i : J => value w (v i)
  have bound : Bound g (m*(b*c)) := by
    intro j
    simp only [Nat.cast_mul,g]
    exact value_bound p (fits j) q
  have card : Fintype.card J ≤ (c+1)^m := size q
  have h : value g u = 0 := (value_mix w v u).symm.trans e
  apply build (P:=fun y => Made (solves (insert w s)) (next m b c) (mix v y)) bound card
    (by rw [mix_zero];exact made_zero) (fun t z x y => by rw [mix_add];exact x.add y) _ h
  intro y hy by'
  refine basic ?_ (mix_limit (fun i => fits i) by' card)
  intro r hr
  rw [value_mix]
  rcases mem_insert.mp hr with rfl|hr
  · exact hy
  have z : ∀ j, value r (v j) = 0 := fun j => ok j r hr
  unfold value
  apply Finset.sum_eq_zero
  intro j _
  exact mul_eq_zero_of_left (z j) _

def cap (m b : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => max 1 (next m b (cap m b j))

theorem cap_one (m b k : ℕ) : 1 ≤ cap m b k := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact le_max_left _ _

theorem promote {P Q : (I → ℕ) → Prop} (h : Made P c x) (b : c ≤ d)
    (eq : ∀ y, P y → Limit y c → Q y) : Made Q d x := by
  obtain ⟨a,rfl⟩ := h
  let f (j : Piece P c) := read j
  have one (j : Piece P c) : Made Q d (f j) :=
    basic (eq _ (ok j) (fits j)) (fun i => (fits j i).trans b)
  have scaled (j : Piece P c) (n : ℕ) : Made Q d (n • f j) := by
    induction n with
    | zero => rw [zero_smul]; exact made_zero
    | succ n ih => rw [succ_nsmul]; exact ih.add (one j)
  have partialSum (s : Finset (Piece P c)) : Made Q d (∑ j ∈ s, a j • f j) := by
    induction s using Finset.induction_on with
    | empty => rw [sum_empty];exact made_zero
    | @insert j s hn ih => rw [sum_insert hn];exact (scaled j _).add ih
  have r : mix read a = ∑ j, a j • f j := by
    ext i
    simp [mix,Finset.sum_apply,f]
  rw [r]
  exact partialSum _

theorem bounded (s : Finset (I → ℤ)) (a : s.card ≤ k) (p : ∀ w ∈ s, Bound w b)
    (q : Fintype.card I ≤ m) (h : solves s x) :
    Made (solves s) (cap m b k) x := by
  induction k generalizing s with
  | zero =>
    obtain rfl := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero a)
    exact empty x
  | succ k ih =>
    rcases s.eq_empty_or_nonempty with e|r
    · subst s
      exact promote (empty x) (cap_one _ _ _) (fun _ t _ => t)
    obtain ⟨w,hw⟩ := r
    have z : (s.erase w).card ≤ k := by rw [card_erase_of_mem hw];omega
    have t := ih _ z (fun v g => p v (mem_of_mem_erase g))
      (fun v g => h v (mem_of_mem_erase g))
    have y := adjoin (p w hw) q t (h w hw)
    rw [insert_erase hw] at y
    exact promote y (le_max_right _ _) (fun _ u _ => u)

end WilliamsSSE.Paper.Cone
end
