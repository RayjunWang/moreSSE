import Paper.GuardLine

/-! # Finite cuts preserve the observations through short shears -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Decoration
open Williams Williams.Rounding Williams.Rounding.Hub
open Matrix PowerSeries Filter
variable {I Λ : Type} [Fintype I] [DecidableEq I]
variable {N k l : ℕ} {o : Option I → Λ} {r a : ℝ} {w : S}
variable {A B C D : Matrix I I S} {x y : I → S}
local notation "M" => Matrix I I S

theorem lower_goes {U V : Matrix (Option I) (Option I) S} {j : ℕ}
    (p : Goes j U V A B) (h : 0 < k) (l : k ≤ j) : Goes k U V A B := by
  induction p with
  | stay p => exact .stay p
  | edge v a _ c h' d => exact .edge v a h (l.trans c) h' d
  | hub i n b u h' d => exact .hub i n b (l.trans u) h' d
  | join _ _ ih ig => exact ih.join ig
  | dual _ ih => exact ih.dual
  | back _ e v a f ih => exact ih.back e v a f

theorem Colored.lower {U V : Matrix (Option I) (Option I) S} {j : ℕ}
    (p : Colored N o j U V A B) (h : 0 < k) (l : k ≤ j) : Colored N o k U V A B :=
  ⟨lower_goes p.goes h l,p.left,p.right⟩

theorem guarded_plus (v : Letter I l) (guard : o (some v.j) = o none) (a : v.pos=true) (hk : 0 < k) (hl : k ≤ l)
    (hr : 0 < r) (p : FiniteData w A x y) (c : Chart r A x y)
    (t : Chart r (v.value.val*A) (v.value.val *ᵥ x) y) :
    ∀ᶠ L in atTop, Colored N o k (sectionAt w L A x y)
      (sectionAt w L (v.value.val*A) (v.value.val *ᵥ x) y) v.value.val 1 := by
  have z := occurrence c hr v a t
  filter_upwards [eventually_ge_atTop (N+1),eventually_ge_atTop v.degree,p.finite_cut hr c,(p.move v).finite_cut hr t]
    with L early h g g'
  rw [← cut_early w A x y _ _ h] at z
  have e := Colored.edge (N:=N) v a hk hl g z (.inr guard)
  rw [sectionAt,lift_row] at e
  apply e.then_skip
  have m : Same (v.value.val *ᵥ chop L x) (chop L (v.value.val *ᵥ x)) :=
    ((Same.from_cut p.entry L).symm.shear v).trans (Same.from_cut (p.move v).entry L)
  have d : k ≤ L := (hl.trans v.lag).trans h
  exact (Colored.high early (common L e.valid.2 g' ((Slow.trim _ le_rfl).move v.value.val)
    (Slow.trim _ le_rfl) (Slow.trim _ le_rfl) (Slow.trim _ le_rfl) m
    (fun i => by rw [sub_self]; exact IP.zero))).lower hk d

theorem guarded_row (v : Letter I l) (guard : o (some v.j) = o none) (hk : 0 < k) (hl : k ≤ l)
    (hr : 0 < r) (p : FiniteData w A x y) (c : Chart r A x y)
    (t : Chart r (v.value.val*A) (v.value.val *ᵥ x) y) :
    ∀ᶠ L in atTop, Colored N o k (sectionAt w L A x y)
      (sectionAt w L (v.value.val*A) (v.value.val *ᵥ x) y) v.value.val 1 := by
  by_cases a : v.pos=true
  · exact guarded_plus v guard a hk hl hr p c t
  have e : v.flip.pos = true := by simp [Letter.flip,a]
  have u : v.flip.value.val*v.value.val = 1 := by rw [Letter.flip_val]; exact v.value.inv_val
  have s : v.value.val*v.flip.value.val = 1 := by rw [Letter.flip_val]; exact v.value.val_inv
  have g : Chart r (v.flip.value.val*(v.value.val*A)) (v.flip.value.val *ᵥ v.value.val *ᵥ x) y := by
    rwa [← mul_assoc,mulVec_mulVec,u,one_mul,one_mulVec]
  have h := guarded_plus (N:=N) v.flip guard e hk hl hr (p.move v) t g
  rw [← mul_assoc,mulVec_mulVec,u,one_mul,one_mulVec] at h
  exact h.mono fun _ z => z.back s u (one_mul _) (one_mul _)

theorem guarded_col (v : Letter I l) (guard : o (some v.i) = o none) (hk : 0 < k) (hl : k ≤ l)
    (hr : 0 < r) (p : FiniteData w A x y) (c : Chart r A x y)
    (t : Chart r (A*v.value.val) x (y ᵥ* v.value.val)) :
    FiniteData w (A*v.value.val) x (y ᵥ* v.value.val) ∧
    ∀ᶠ L in atTop, Colored N o k (sectionAt w L A x y)
      (sectionAt w L (A*v.value.val) x (y ᵥ* v.value.val)) 1 v.value.val := by
  have h : Chart r (v.swap.value.val*Aᵀ) (v.swap.value.val *ᵥ y) x := by
    rw [Letter.swap_val,← transpose_mul,mulVec_transpose]
    exact t.swap
  have m := (p.swap.move v.swap).swap
  rw [Letter.swap_val,transpose_mul,transpose_transpose,transpose_transpose,mulVec_transpose] at m
  refine ⟨m,?_⟩
  filter_upwards [guarded_row (N:=N) v.swap guard hk hl hr p.swap c.swap h] with L u
  have g := u.dual
  rwa [sectionAt,sectionAt,board_swap,board_swap,Letter.swap_val,transpose_one,
    transpose_mul,transpose_transpose,transpose_transpose,mulVec_transpose] at g

theorem guarded_routes (hk : 0 < k) (hr : 0 < r)
    (m : GuardPlain o r k A x y B C) (p : FiniteData w A x y) :
    FiniteData w (B*A*C) (B *ᵥ x) (y ᵥ* C) ∧
    ∀ᶠ L in atTop, Colored N o k (sectionAt w L A x y)
      (sectionAt w L (B*A*C) (B *ᵥ x) (y ᵥ* C)) B C := by
  induction m with
  | stay h =>
    rw [one_mul,mul_one,one_mulVec,vecMul_one]
    exact ⟨p,(p.finite_cut hr h).mono fun _ g => .stay g⟩
  | row v guard hl c t =>
    rw [mul_one,vecMul_one]
    exact ⟨p.move v,guarded_row v guard hk hl hr p c t⟩
  | col v guard hl c t =>
    rw [one_mul,one_mulVec]
    exact guarded_col v guard hk hl hr p c t
  | join _ _ ih ig =>
    obtain ⟨z,h⟩ := ih p
    obtain ⟨q,b⟩ := ig z
    constructor
    · simpa only [mulVec_mulVec,vecMul_vecMul,mul_assoc] using q
    filter_upwards [h,b] with L a e
    simpa only [mulVec_mulVec,vecMul_vecMul,mul_assoc] using a.join e

end WilliamsSSE.Paper.Decoration
end
