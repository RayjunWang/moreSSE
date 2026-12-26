import Paper.RegisterCall

/-! # Accounting for loops and table calls -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {m t k l d x y z : ℕ} {a b c : Result} {E : Env} {e : Tape}

theorem raw_repeat {u : ℕ → ℕ} {f : ℕ → ℕ → Result} (v : Valid m t a (u 0))
    (w : ∀ i, i<d → Valid m t (f i (u i)) (u (i+1))) :
    let r := Result.repeatAt f a d
    r.value=u d ∧ r.height≤t ∧ r.calls ≤ (d+1)*(m+4)^t := by
  induction d with
  | zero => simpa [Result.repeatAt,Valid] using v
  | succ d ih =>
    obtain ⟨j,r,l⟩ := ih fun i h => w i (by omega)
    rw [Result.repeatAt]
    simp only [j,Result.thenDo]
    have p := w d (Nat.lt_succ_self _)
    rw [Nat.succ_mul (d+1)]
    exact ⟨p.1,max_le r p.2.1,Nat.add_le_add l p.2.2⟩

theorem Valid.loop {u : ℕ → ℕ} {f : ℕ → ℕ → Result} (r : Valid m t b d) (g : d ≤ m)
    (v : Valid m t a (u 0)) (w : ∀ i, i<d → Valid m t (f i (u i)) (u (i+1))) :
    Valid m (t+1) (b.thenDo (Result.repeatAt f a d)).next (u d) := by
  obtain ⟨s,h,c⟩ := raw_repeat v w
  refine step s (max_le r.2.1 h) ?_
  change b.calls + (Result.repeatAt f a d).calls ≤ _
  apply (Nat.add_le_add r.2.2 c).trans
  rw [add_comm,← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ (by omega)

theorem table_calls {T : ℕ → Cells} {f : Tape → ℕ → Result} (v : Fits m t E e)
    (zero : ∀ i r, ¬ T 0 i r)
    (step : ∀ l, l ≤ d → ∀ i y, T (l+1) i y → ∀ s a, Fits m s (T l :: E) a →
      Valid m (s+k) (f a (Nat.pair x (Nat.pair l i))) y) :
    ∀ l, l ≤ d+1 → ∀ i y, T l i y → Valid m (t+l*k) (invoke f e x l i) y := by
  intro l
  induction l with
  | zero => exact fun _ i y h => (zero i y h).elim
  | succ l ih =>
    intro h i y p
    rw [invoke,Nat.succ_mul,← add_assoc]
    exact step l (by omega) i y p _ _
      (.cons (ih (by omega)) (v.mono (Nat.le_add_right ..)))

end WilliamsSSE.Paper.Machine
end
