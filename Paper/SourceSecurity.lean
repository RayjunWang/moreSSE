import Paper.GeneratorError
import Paper.PaddedCircuit

/-! # Computational indistinguishability of the whole batch output -/
set_option autoImplicit false
noncomputable section
namespace SSEID.Hill
open Game Binding Circuit Rates Finset
open scoped Classical
variable {X Y Z J : Type} {m n k d a b c : ℕ} {S : Code X}
open Filter

variable {F : ∀ n, Vec n → Vec n}
abbrev Tests (F : ∀ n, Vec n → Vec n) := ∀ n, Public (F n) → Bool

theorem fixed_coins (h : OneWay F) {g : ∀ n, Vec n → Vec n}
    (p : Gets (raw id) (raw id) g) :
    Negligible (fun n => (succeeds (F n) (g n):ℝ)) := by
  have i := Gets.input (Circuit.pair (raw id) (raw (fun _ => 0)))
  have b := h.2 _ (poly_const 0) (fun n y _ => g n y) (p.comp i.fst)
  simpa only [succeeds,avg_const] using b

theorem reduced_rate (h : OneWay F) (t : Tests F) {k c : ℕ → ℕ}
    (p : Poly (fun n => 2^k n)) (hc : Poly c)
    (b : ∀ n, Builds (publicCode (F n)) (single (t n)) (c n))
    (q : ∀ n, Focus (F n) (k n)) :
    Negligible (fun n => (succeeds (F n) (reduced (F n) (t n) (q n)):ℝ)) := by
  exact fixed_coins h (g:=fun n => reduced (F n) (t n) (q n))
    ⟨_,poly_reduction p hc,fun n => compute_reduced _ _ (b n) (q n)⟩

theorem secure_blocks (h : OneWay F) (t : Tests F) {c : ℕ → ℕ} (hc : Poly c)
    (b : ∀ n, Builds (publicCode (F n)) (single (t n)) (c n)) :
    Negligible (fun n => (gap (F n) (t n):ℝ)) := by
  apply tunable (fun n => by unfold gap;positivity) ((poly_offset 2).mul poly_trials)
  intro d
  choose q v using fun n => block_security (F n) (t n)
    (by unfold accuracy; positivity : 0 < accuracy d n) (enough_samples d n)
  have a := reduced_rate h t (poly_samples d) hc b q
  have u := (a.mul ((poly_const 8).mul (poly_samples d))).mul poly_trials
  have z := ((u.add slack_small).mul (poly_offset 2)).add slack_small
  refine ⟨_,z,fun n => ?_⟩
  refine (Rat.cast_le (K:=ℝ)).mpr (v n) |>.trans (le_of_eq ?_)
  unfold loss
  push_cast
  ring

end SSEID.Hill
end
