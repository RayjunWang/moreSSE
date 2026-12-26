import Paper.TimeSigns

/-! # First nonzero sign column and the cancellation step -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Williams.PositiveDelay Matrix Finset WilliamsSSE.Periods
open WilliamsSSE.Signed (Mat)
open Machine (toggleEntry)
open Sweep
variable {m k l : X → ℕ} {E : ∀ x, Mat (m x) (m x)}
  {C : ∀ x, Sweep.Field (n x)} {F H : ∀ x, SG.Vector (n x)}
  {i : ∀ x, Fin (n x)} {j : ∀ x, Fin (n x+1)}

theorem firstCol_eq {N : ℕ} (C : Sweep.Field N) (i : Fin N) :
    (List.ofFn (Equiv.refl (Fin N))).find? (testCol C i) = firstCol C i := by
  rw [List.ofFn_eq_map,firstCol];simp

theorem SignTable.selected (w : SignTable Γ C) (d : Brief Γ n) (a : Index Γ i) :
    Colors Γ fun x => selected (C x) (i x) := by
  intro Y Δ v j r
  refine (d.pull v).findCase (e:=fun y => Equiv.refl (Fin (n (v y))))
    (P:=fun y => testCol (C (v y)) (i (v y))) ?_ (.lit 0) ?_ ?_
  · intro Z Θ u k s
    have t : Index Θ fun z => (k z).castSucc := s.can
    exact ((w (v.comp u) t).zeroAt (a.pull (v.comp u))).not.congr
      fun _ => decide_eq_true_iff.symm
  · intro y h
    rw [firstValue,firstCol_eq] at h
    dsimp only
    unfold Sweep.selected
    rw [h]
    rfl
  intro Z Θ u k s h
  have t : Index Θ fun z => (k z).castSucc := s.can
  refine ((w (v.comp u) t).get (r.pull u)).congr fun z => ?_
  have e := h z
  rw [firstValue,firstCol_eq] at e
  dsimp only
  unfold Sweep.selected
  rw [e]
  rfl

theorem Colors.cancel (p : Colors Γ F) (q : Colors Γ H) (a : Index Γ i) :
    Colors Γ fun x => cancelAt (i x) (H x) (F x) :=
  ite (p.zeroAt a) p (p.sub q)

theorem SignTable.update (w : SignTable Γ C) (d : Brief Γ n) (a : Index Γ i) :
    SignTable Γ fun x => Sweep.update (C x) (i x) := by
  intro Y Δ v j r
  exact (w v r).cancel ((w.selected d a).pull v) (a.pull v)

end WilliamsSSE.Paper.Fast
end
