import Paper.CornerRounded
import Paper.RadicalFlag

/-! # Reducing rational coefficients modulo a finite image order -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order Module
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f g x y z t : E} {n m k j h : ℕ} {π : E →+* F}
variable {O : Object Λ z e} {u v : Loop O} {I : Ideal E}
  {P : Subgroup (Loop O)}
variable [Algebra ℚ E] {s H B r L : ℕ} {o : Basis (Fin s) ℚ E}

theorem Box.nat (a : Box Λ o I e H x) (n : ℕ) : Box Λ o I e (n*H) (n • x) := by
  refine ⟨(partOf I e).nsmul_mem a.1 _,Λ.nsmul_mem a.2.1 _,?_⟩
  intro i
  rw [map_nsmul,Finsupp.nsmul_apply,nsmul_eq_mul,abs_mul,Nat.abs_cast,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (a.2.2 i) (by positivity)

theorem Box.segment (a : Box Λ o I e H x) {c : ℚ} (z : 0<n)
    (p : 0≤c) (q : c≤n) : Rounded Λ o I e (n*H) (c • x) := by
  have w : (0:ℚ)<n := by exact_mod_cast z
  have g := Blend.mix (Rounded.zero (Λ:=Λ) (o:=o) (I:=I) (e:=e) (H:=n*H))
    (Blend.here (a.nat n)) (div_nonneg p w.le) ((div_le_one w).mpr q)
  rwa [smul_zero,zero_add,← Nat.cast_smul_eq_nsmul ℚ,smul_smul,div_mul_cancel₀ _ w.ne'] at g

theorem Rounded.sum {ι : Type} (p : Finset ι) (u : ι → E)
    (a : ∀ i ∈ p, Rounded Λ o I e H (u i)) :
    Rounded Λ o I e (p.card*H) (∑ i ∈ p, u i) := by
  classical
  induction p using Finset.induction_on with
  | empty => rw [Finset.sum_empty];exact Rounded.zero
  | @insert i p h ih =>
    rw [Finset.sum_insert h,Finset.card_insert_of_notMem h,Nat.succ_mul,add_comm]
    exact (a i (Finset.mem_insert_self _ _)).add (ih fun j t => a j (Finset.mem_insert_of_mem t))

theorem Box.round (a : Box Λ o I e H x) (z : 0<n) (c : ℚ) :
    Rounded Λ o I e (n*H) (c • x + Radical.correction n c • x) := by
  have q := Radical.reduce (a:=c) z
  rw [← Int.cast_smul_eq_zsmul ℚ,← add_smul]
  exact a.segment z q.1 q.2.le

omit [Algebra ℚ E] in
theorem change_terms (p : 1≤k) (g : n • x ∈ represented P I p) (c : ℚ) :
    Radical.correction n c • x ∈ represented P I p := by
  have h := (represented P I p).zsmul_mem g (-⌊c/n⌋)
  rw [← Nat.cast_smul_eq_nsmul ℤ,smul_smul,mul_comm] at h
  exact h

end WilliamsSSE.Paper.Corner
end
