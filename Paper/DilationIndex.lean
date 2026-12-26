import Paper.DilationColour

/-! # Two formulas for the total rotation modulo a prime power -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Dilation
open Williams Williams.StationaryTriangles Matrix Patterns Signed Orders Periods
open scoped Fin.CommRing Fin.NatCast
variable {m n d N k j c : ℕ} [NeZero m] [NeZero d]
open Bridge Williams.PositiveDelay Polynomial
open Decoration Orbits
variable {q p r i : ℕ} [NeZero q]

abbrev Reps (c m d : ℕ) [NeZero m] [NeZero d] := (wheel d (graph c m)).Base

abbrev move (c m d : ℕ) [NeZero m] [NeZero d] := (motion c m d).iso

theorem edge_eq (u : Reps c m d) (i : Fin d) :
    ((move c m d).perm u).val.val.val (i+(move c m d).displacement u) =
      ((u.val.val.val i).1+1,(u.val.val.val i).2) := by
  have e := (wheel d (graph c m)).decode ((move c m d).e u.val)
  exact (congrArg (fun z : Exact d (graph c m) => z.val.val i) e).trans
    (motion_at u.val.val i)

theorem phase_index (a : q ∣ d) (b : q ∣ m) (c : ℕ) :
    red a (move c m d).index = (Fintype.card (Reps c m d) : Fin q) := by
  let f := move c m d
  let t (x : Reps c m d) := red b (x.val.val.val 0).1
  have h (x : Reps c m d) :
      t (f.perm x) + red a (f.displacement x) = t x + 1 := by
    have e := congrArg Prod.fst (edge_eq x 0)
    change (((f.perm x).val.val.val (0+ f.displacement x)).1) = _ at e
    have h₀ := phase_at (f.perm x).val.val 0 (f.displacement x).val
    rw [Fin.cast_val_eq_self] at h₀
    rw [h₀] at e
    apply_fun red b at e
    rw [map_add,map_add,red_one,red_cast] at e
    exact e
  have e := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => h i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Equiv.sum_comp,
    Finset.sum_const,Finset.card_univ,nsmul_one,← map_sum (red a)] at e
  exact add_left_cancel e

theorem colour_index (pp : Nat.Prime p) (v : q = p^r)
    (a : q ∣ d) (b : ¬q ∣ m) (c : ℕ) :
    red a (move c m d).index = 0 := by
  let f := move c m d
  let t (x : Reps c m d) := red a (start x.val.val)
  have h (x : Reps c m d) : red a (f.displacement x) + t x = t (f.perm x) := by
    have e : letters x.val.val 0 = letters (f.perm x).val.val (f.displacement x) := by
      funext i
      simp only [letters,add_zero]
      exact (congrArg Prod.snd (edge_eq x i)).symm
    rw [← show red a (start x.val.val) = t x from rfl,← map_add]
    exact difference (f.perm x).val (matching e) pp v a b
  have e := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => h i)
  rw [Finset.sum_add_distrib,Equiv.sum_comp,← map_sum] at e
  exact add_right_cancel (e.trans (zero_add _).symm)

end WilliamsSSE.Paper.Dilation
end
