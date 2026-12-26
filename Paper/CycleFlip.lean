import Paper.CycleSlots

/-! # Exchange charges at every truncation, including absent slots -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Cycles
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer Williams.StationaryTriangles
open WilliamsSSE.Bridge WilliamsSSE.Rotation WilliamsSSE.Detection
open Matrix Polynomial Filter WilliamsSSE.Delay
variable {N k m d l : ℕ} {I : Type} [Fintype I] [DecidableEq I] {e : I ↪ ℕ}
  {M : Type} [AddCommGroup M] [Module Z M]

open Williams.PositiveDelay

theorem project_price {Q : Matrix (Fin m) (Fin m) ℤ} {y x : Fin m → M}
    (le : N ≤ k) (p : Model (Bridge.turn Q) y) (q : Model (Bridge.turn Q) x) :
    SG.project le (price (SG.rule k) Q Q y x) = price (SG.rule N) Q Q y x := by
  symm
  apply Charge.price_eq _ p
  obtain ⟨i,U,t,a⟩ := charged (SG.rule k) p q
  refine ⟨i,U,?_,a⟩
  have h := Characters.push_chain (SG.project le) t
  rw [map_add,map_nsmul,SG.restrict_rule le] at h
  rw [← SG.restrict_rule le]
  rw [← SG.restrict_rule le] at h
  exact h

theorem exchange [NeZero d] {g : Fin d → M} (a : Model (Circuit.system d) g)
    (N : ℕ) {A : Matrix (Fin m) (Fin m) ℤ} {x : Fin m → M × M}
    (t : Model (Bridge.turn A) x) :
    price (SG.rule N) A A (Switch.flip M ∘ x) x = SG.sign N d := by
  have le := Nat.le_add_right N d
  rw [← project_price le (Phase.names_model t Switch.bijective) t,
    Switch.price_flip a (Nat.le_add_left d N) t,SG.project_sign]

theorem exchange_relative [NeZero d] {g : Fin d → M} (a : Model (Circuit.system d) g)
    {P : Matrix I I Z} {x : I → M × M} (b : Model P x)
    (h : 0 < N) (lt : N < k) (c : Elementary.layer P 0 = 1)
    (t : Lifts e (k+k) P P (Switch.flip M ∘ x) x) (len : N < 2^l*d) :
    push (downgrade (show N ≤ k+k by omega)) (t.relative (by omega)) =
      (Layers.encode h (∑ i ∈ Finset.range l,
        (2^i*d) • generator N (2^(i+1)*d))).val := by
  have s : Model (Bridge.turn (ints (Switch.double d))) (Stack.names g g) := by
    rw [Switch.double_int]
    exact Stack.model a a
  rw [← Layers.compare_action h lt c b Switch.bijective t s,exchange a N s,series len]

end WilliamsSSE.Paper.Cycles
end
