import Paper.GuardCuts

/-! # The two sweeps at a moved cutting point -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Decoration
open Williams Williams.Rounding Williams.Crossing Matrix
open PowerSeries Rounding.Hub Phase Estimate Finset
variable {I J : Type} [Fintype I] [DecidableEq I] [DecidableEq J] [Fintype J]
variable {p : Matching I J} {U V : Finset J}
  {k N : ℕ} {r R f : ℝ} {A B D H : Matrix I I S} {L : I → S}
  {d e : J → ℕ} {s : Estimate.Scale} {α β : I → ℤ} {x y : I → ℝ}
  {P Q T : I → S} {z w : S}

omit [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J] in
open Classical in
def hidden (p : Matching I J) : Option I → Option I
  | none => none
  | some i => @ite _ (∃ a, i = p.aux a) (Classical.propDecidable _) none (some i)

omit [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J] in
theorem hidden_aux (p : Matching I J) (a : J) :
    hidden p (some (p.aux a)) = hidden p none := by
  simp [hidden]

omit [Fintype J] in
theorem guard_steps (p : Matching I J) (h : ∀ a, 0 < d a) (w : Bool)
    (t : ∀ V ⊆ U, Usable r (p.mix V (fun a => (p.letters h w a).param)*A)) :
    GuardLine (hidden p) r 1 A (p.mix U (fun a => (p.letters h w a).param)) 1 := by
  induction U using Finset.induction with
  | empty =>
    rw [Matching.empty]
    exact .stay (by simpa using t ∅ (Finset.Subset.refl _))
  | @insert a U ha ih =>
    have g := t _ (Finset.subset_insert a U)
    have m := t _ (Finset.Subset.refl _)
    rw [p.insert ha,Matrix.mul_assoc] at m
    have q := GuardLine.row (o := hidden p) (p.letters h w a) (hidden_aux p a) (le_refl 1) g m
    have z := ih (fun V j => t V (j.trans (Finset.subset_insert a U)))
    rw [p.insert ha]
    simpa only [mul_one] using! z.join (by rw [mul_one]; exact q :
      GuardLine (hidden p) r 1 (p.mix U (fun a => (p.letters h w a).param)*A*1) (p.letters h w a).value.val 1)

theorem guard_sweep (p : Matching I J) (w : Bool) (h : ∀ a, 0 < d a) (l : ∀ a, 0 < e a)
    {P Q : J → S} (a : P = fun j => (p.letters h w j).param)
    (b : Q = fun j => (p.letters l w j).param)
    (t : ∀ U V, Usable r (p.mix U P*A*(p.mix V Q)ᵀ)) :
    GuardLine (hidden p) r 1 A (p.mix univ P) (p.mix univ Q)ᵀ := by
  have m : GuardLine (hidden p) r 1 A (p.mix univ P) 1 := by
    rw [a]
    refine guard_steps p h w (fun U _ => ?_)
    simpa only [Matching.empty,transpose_one,mul_one,a] using t U ∅
  have n : GuardLine (hidden p) r 1 (p.mix univ P*A)ᵀ (p.mix univ Q) 1 := by
    rw [b]
    refine guard_steps p l w (fun V _ => ?_)
    simpa only [transpose_mul,transpose_transpose,b] using usable_trans (t univ V)
  have u := transpose_guard n
  rw [transpose_transpose,transpose_one] at u
  simpa only [one_mul] using m.join (by rw [mul_one];exact u :
    GuardLine (hidden p) r 1 (p.mix univ P*A*1) 1 (p.mix univ Q)ᵀ)

theorem split_line (h : Cut p L d e)
    (t : Estimate.Profile s r R k 7 15 α β H x y)
    (v : Radii s r R k) (u : 0 < k) (a : Separated p α) (b : Separated p β)
    (l : Zones α) (m : Zones β) :
    GuardLine (hidden p) r 1 (start L-H) (p.mix univ (negPow d)) (p.mix univ (negPow e))ᵀ := by
  refine guard_sweep p false h.pre h.post rfl rfl ?_
  intro U V
  rw [Matrix.mul_sub,Matrix.sub_mul]
  exact usable (h.goodAt U V) v u (split_profile t v a b U V d e) l m (by decide)

theorem collapse_line (h : Cut p L d e)
    (t : Estimate.Profile s r R k 59 17 level level H x y)
    (v : Radii s r R k) (u : 0 < k) :
    GuardLine (hidden p.flip) r 1 (p.mix univ (negPow d) * start L * (p.mix univ (negPow e))ᵀ - H)
      (p.flip.mix univ (posPow e)) (p.flip.mix univ (posPow d))ᵀ := by
  refine guard_sweep p.flip true h.post h.pre rfl rfl ?_
  intro U V
  rw [Matrix.mul_sub,Matrix.sub_mul,h.join]
  exact usable (h.reverse.goodAt _ _) v u (collapse_profile t v p.flip U V e d)
    zones_zero zones_zero (by decide)

end WilliamsSSE.Paper.Decoration
end
