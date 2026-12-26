import Paper.LocalityMove

/-! # Comparing two rectangular moves on the same height sets -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Locality
open Williams Williams.StationaryTriangles WilliamsSSE.Calm WilliamsSSE.Bridge
open Matrix Polynomial WilliamsSSE.Delay WilliamsSSE.Elementary Filter
variable {I : Type} [Fintype I] [DecidableEq I] {M : Type} [AddCommGroup M] [Module Z M]
  {N m k d w H : ℕ} {A B D C E T : Block I} {a b : I → M}
  {s : I → ℤ} {P Q : Matrix I I Z}
variable {J : Type} [Fintype J] [DecidableEq J] {t : J → ℤ} {n : ℕ}
  {R : Matrix I J ℤ} {S T' : Matrix J I ℤ} {F G : Block J} {x y : J → M}
  {l : I ↪ J} {o : Fin m ≃ I} {p : Fin n ≃ J}

abbrev value (N : ℕ) (o : Fin m ≃ I) (A B : Block I) (a b : I → M) :=
  Bridge.price (SG.rule N) (A.submatrix o o) (B.submatrix o o) (a ∘ o) (b ∘ o)

omit [DecidableEq J] in
theorem across (N : ℕ) (f : R*S=A) (g : S*R=F) (h : Model (turn A) a)
    (z : Marks.cols a (cm R) = x) (o : Fin m ≃ I) (p : Fin n ≃ J) :
    Bridge.price (SG.rule N) (A.submatrix o o) (F.submatrix p p) (a ∘ o) (x ∘ p) =
      (SG.rule N).cost (R.submatrix o p) (S.submatrix p o) := by
  have r := Charge.step (SG.rule N) (R.submatrix o p) (S.submatrix p o) (a ∘ o)
  rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,
      show cm (R.submatrix o p) = (cm R).submatrix o p from rfl,
      Bridge.rename,z,f,g] at r
  exact r.price_eq (numbered h o)

theorem next_model (f : R*S=A) (g : S*R=F) (h : Model (turn A) a)
    (z : Marks.cols a (cm R) = x) : Model (turn F) x := by
  subst A F x
  exact h.transfer (k:=1) (Matrix.mul_assoc _ _ _) (Matrix.mul_assoc _ _ _)
    (pow_one _).symm (pow_one _).symm

theorem same_value (h : Model (turn A) a) (j : Model (turn B) b)
    (u : R*S=A) (v : S*R=F) (w : R*T'=B) (e : T'*R=G)
    (c : Marks.cols a (cm R) = x) (d : Marks.cols b (cm R) = y)
    (r : ∀ i j, R i j ≠ 0 → s i = t j)
    (l : ∀ i j, S i j ≠ 0 → t i ≤ s j + 1)
    (k : ∀ i j, T' i j ≠ 0 → t i ≤ s j + 1)
    (bnd : ∀ i j, s j < t i + (N:ℤ) → S i j = T' i j)
    (o : Fin m ≃ I) (p : Fin n ≃ J) :
    value N o A B a b = value N p F G x y := by
  have src := numbered h o
  have mid := numbered j o
  have dst := numbered (next_model w e j d) p
  have t₁ := numbered (next_model u v h c) p
  have eq := (price_add (SG.rule N) src mid dst).symm.trans (price_add _ src t₁ dst)
  rw [across N w e j d,across N u v h c] at eq
  have q := price (N:=N) (h:=s ∘ o) (f₂:=t ∘ p) (U:=R.submatrix o p)
    (V:=S.submatrix p o) (W:=T'.submatrix p o)
    (fun _ _ => r _ _) (fun _ _ => l _ _) (fun _ _ => k _ _) (fun _ _ => bnd _ _)
  rw [q,add_comm _ ((SG.rule N).cost _ _)] at eq
  exact add_left_cancel eq

end WilliamsSSE.Paper.Locality
end
