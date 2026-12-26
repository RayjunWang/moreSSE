import Paper.LocalityJet

/-! # Cancellations for arbitrary finite products of basis shears -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Locality
open Williams Williams.StationaryTriangles WilliamsSSE.Calm WilliamsSSE.Bridge
open Matrix Polynomial WilliamsSSE.Delay WilliamsSSE.Elementary Filter
variable {I : Type} [Fintype I] [DecidableEq I] {M : Type} [AddCommGroup M] [Module Z M]
  {N m k d w H : ℕ} {A B D C E T : Block I} {a b : I → M}
  {s : I → ℤ} {P Q : Matrix I I Z}
open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Congruence Williams.Congruence.Slots
variable {e : I ↪ ℕ} {U V W : Matrix I I Z}

theorem linked (l : C*D=1) (r : D*C=1) (s : StableWord (cm C))
    {i j : I} (ne : i ≠ j) (z : ℤ) (h : N < d)
    (u : layer P 0 = 1) (m : Model P (Marks.cols a
      (cm D * Delay.factor d (Matrix.single i j z) * cm C))) :
    let U := cm D * Delay.factor d (Matrix.single i j z) * cm C
    ∀ᶠ H : ℕ in atTop, Link N (companion H P) (companion H (U*P))
      (labels H (Marks.cols a U)) (labels H a) := by
  let F := Delay.factor d (Matrix.single i j z)
  let U := cm D * F * cm C
  have p : Deep N U := .shear C D l r s i j ne z d h
  have t : Steps N F := .mono i j ne z d h
  have x := basis_model l r m
  rw [basis_cols l] at x
  have w := t.rows (based_basis l u) x
  obtain ⟨a₁,k⟩ := fits u
  obtain ⟨a₂,b⟩ := fits (aug_mul p.initial u)
  have eq : cm C*(U*P)*cm D = F*(cm C*P*cm D) := by
    unfold U
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (cm C) (cm D),const_mul l,Matrix.one_mul]
  filter_upwards [w,eventually_ge_atTop a₁,eventually_ge_atTop a₂] with H v y q
  refine transport l r (p.agree P) (Delay.model (k.mono y) m) (Delay.model (b.mono q)
    (p.model m)) ?_
  rw [eq]
  rw [basis_cols l]
  exact v

theorem Deep.rows (p : Deep N U) (u : layer P 0 = 1) (m : Model P (Marks.cols a U)) :
    ∀ᶠ H : ℕ in atTop, Link N (companion H P) (companion H (U*P))
      (labels H (Marks.cols a U)) (labels H a) := by
  induction p generalizing P a with
  | one => exact Steps.empty.rows u m
  | shear C D l r s i j ne z d h => exact linked l r s ne z h u m
  | @mul U V p q ih jh =>
    rw [Bridge.cols_mul] at m ⊢
    rw [Matrix.mul_assoc]
    exact ((jh u m).and (ih (aug_mul q.initial u) (q.model m))).mono fun _ h => h.1.join h.2

end WilliamsSSE.Paper.Locality
end
