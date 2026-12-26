import Paper.Colored

/-! # Restricting short operations to an unobserved target -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Decoration
open Williams Williams.Rounding Williams.Rounding.Hub
open Matrix PowerSeries Filter
variable {I Λ : Type} [Fintype I] [DecidableEq I]
variable {N k l : ℕ} {o : Option I → Λ} {r a : ℝ} {w : S}
variable {A B C D : Matrix I I S} {x y : I → S}
local notation "M" => Matrix I I S

inductive GuardLine (o : Option I → Λ) (r : ℝ) (k : ℕ) : M → M → M → Prop where
  | stay {A : M} : Usable r A → GuardLine o r k A 1 1
  | row {A : M} {l : ℕ} (x : Letter I l) : o (some x.j) = o none → k ≤ l → Usable r A → Usable r (x.value.val*A) →
      GuardLine o r k A x.value.val 1
  | col {A : M} {l : ℕ} (x : Letter I l) : o (some x.i) = o none → k ≤ l → Usable r A → Usable r (A*x.value.val) →
      GuardLine o r k A 1 x.value.val
  | join {A X Y S T : M} : GuardLine o r k A X Y → GuardLine o r k (X*A*Y) S T →
      GuardLine o r k A (S*X) (Y*T)
inductive GuardPlain (o : Option I → Λ) (r : ℝ) (k : ℕ) : M → (I → S) → (I → S) → M → M → Prop where
  | stay {A : M} {x y : I → S} : Chart r A x y → GuardPlain o r k A x y 1 1
  | row {A : M} {l : ℕ} {x y : I → S} (v : Letter I l) : o (some v.j) = o none → k ≤ l → Chart r A x y →
      Chart r (v.value.val*A) (v.value.val *ᵥ x) y → GuardPlain o r k A x y v.value.val 1
  | col {A : M} {l : ℕ} {x y : I → S} (v : Letter I l) : o (some v.i) = o none → k ≤ l → Chart r A x y →
      Chart r (A*v.value.val) x (y ᵥ* v.value.val) → GuardPlain o r k A x y 1 v.value.val
  | join {A P Q L R : M} {x y : I → S} : GuardPlain o r k A x y P Q →
      GuardPlain o r k (P*A*Q) (P *ᵥ x) (y ᵥ* Q) L R → GuardPlain o r k A x y (L*P) (Q*R)

theorem GuardLine.upgrade (w : GuardLine o r k A B C) (h : Strong r A x y) :
    GuardPlain o r k A x y B C ∧ Strong r (B*A*C) (B *ᵥ x) (y ᵥ* C) := by
  induction w generalizing x y with
  | stay g =>
    rw [one_mul,mul_one,one_mulVec,vecMul_one]
    exact ⟨.stay (h.chart g),h⟩
  | row v protect d g e =>
    rw [mul_one,vecMul_one]
    exact ⟨.row v protect d (h.chart g) ((h.row v e).chart e), h.row v e⟩
  | col v protect d g e =>
    rw [one_mul,one_mulVec]
    exact ⟨.col v protect d (h.chart g) ((h.col v e).chart e), h.col v e⟩
  | join _ _ ih ig =>
    obtain ⟨p,q⟩ := ih h
    obtain ⟨m,n⟩ := ig q
    refine ⟨p.join m,?_⟩
    simpa only [Matrix.mulVec_mulVec,Matrix.vecMul_vecMul,mul_assoc] using n
theorem scale_guard (b : 0 < a) (p : GuardPlain o r k A x y B C) :
    GuardPlain o r k A (a • x) (a • y) B C := by
  induction p with
  | stay c => exact .stay (scale_chart b c)
  | row v protect hl c h =>
    apply GuardPlain.row v protect hl (scale_chart b c)
    rw [mulVec_smul]
    exact scale_chart b h
  | col v protect hl c h =>
    apply GuardPlain.col v protect hl (scale_chart b c)
    rw [smul_vecMul]
    exact scale_chart b h
  | join _ _ ih ig =>
    apply ih.join
    rwa [mulVec_smul,smul_vecMul]
theorem transpose_guard (q : GuardLine o r k A B D) : GuardLine o r k Aᵀ Dᵀ Bᵀ := by
  induction q with
  | stay a => rw [transpose_one];exact .stay (Phase.usable_trans a)
  | row w protect b a h =>
    rw [transpose_one,← Letter.swap_val]
    apply GuardLine.col w.swap protect b (Phase.usable_trans a)
    rw [Letter.swap_val,← transpose_mul];exact Phase.usable_trans h
  | col w protect b a h =>
    rw [transpose_one,← Letter.swap_val]
    apply GuardLine.row w.swap protect b (Phase.usable_trans a)
    rw [Letter.swap_val,← transpose_mul];exact Phase.usable_trans h
  | join h f ih ig =>
    rw [transpose_mul,transpose_mul]
    rw [transpose_mul,transpose_mul,← Matrix.mul_assoc] at ig
    exact ih.join ig

end WilliamsSSE.Paper.Decoration
end
