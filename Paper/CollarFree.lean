import Paper.CollarRow

/-! # Products of supported monomials cost zero -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Collar
open Williams WilliamsSSE.Delay WilliamsSSE.Calm WilliamsSSE.Bridge Matrix Polynomial
variable {I : Type} [Fintype I] [DecidableEq I] {H d N : ℕ}
  {M : Type} [AddCommGroup M] [Module Z M]
variable {E F : Block I} {p : ℤ → Block I} {x y z : ℤ}
open Elementary Filter
variable {P Q : Matrix I I Z} {g f : I → M} {w k : ℕ}

inductive Fold (N : ℕ) : Matrix I I Z → Prop
  | mono {F E : Block I} (π : Projection F) (e : F*E=E) (t : E*F=0) (d : ℕ) (h : N < d) :
      Fold N (factor d E)
  | join {A B : Matrix I I Z} (a : Fold N A) (b : Fold N B) : Fold N (A*B)

theorem Fold.inverse (h : Fold N P) : ∃ Q, P*Q=1 ∧ Q*P=1 := by
  induction h with
  | @mono F E π e t d _ =>
    have u := nil e t
    refine ⟨factor d (-E),Delay.inverse u d,?_⟩
    simpa only [neg_neg] using Delay.inverse (E:=-E) (by rw [neg_mul_neg,u]) d
  | join _ _ i j =>
    obtain ⟨R,r,s⟩ := i
    obtain ⟨T,t,u⟩ := j
    exact ⟨T*R,by rw [← mul_assoc,mul_assoc _ _ T,t,mul_one,r],
      by rw [← mul_assoc,mul_assoc T,s,mul_one,u]⟩

theorem Fold.first (h : Fold N P) : layer P 0=1 := by
  induction h with
  | @mono F E π e t d r =>
    simp [Delay.factor,layer_add,layer_one,high_coeff,show 0 ≠ d by omega]
  | join _ _ i j => exact aug_mul i j

theorem Fold.name (w : Fold N P) (m : Model Q (Marks.cols g P)) : Model (P*Q) g := by
  obtain ⟨V,a,b⟩ := w.inverse
  have z := m.row b a
  rwa [← cols_mul,a,cols_id] at z

theorem Fold.rows (w : Fold N P) (u : layer Q 0 = 1) (m : Model Q (Marks.cols g P)) :
    ∀ᶠ H : ℕ in atTop, Link N (companion H Q) (companion H (P*Q))
      (labels H (Marks.cols g P)) (labels H g) := by
  induction w generalizing Q g with
  | @mono F E π e t d h =>
    obtain ⟨r,a⟩ := fits u
    obtain ⟨s,b⟩ := fits (aug_mul (Fold.mono π e t d h).first u)
    exact (eventually_ge_atTop (max r s+d)).mono fun _ l =>
      row π e t h l (a.mono (le_max_left r s)) (b.mono (le_max_right r s)) m
  | @join A B a b f l =>
    rw [cols_mul] at m ⊢
    rw [Matrix.mul_assoc]
    exact ((l u m).and (f (aug_mul b.first u) (b.name m))).mono fun _ h => h.1.join h.2


end WilliamsSSE.Paper.Collar
end
