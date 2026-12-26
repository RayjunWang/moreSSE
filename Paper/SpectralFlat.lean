import Paper.SpectralDilation

/-! # The scaled lattice has zero primary character, including its time correction -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Spectral
open Williams WilliamsSSE.Bridge Polynomial Matrix Finset
open Williams.Restriction Williams.Restriction.Stable Williams.Congruence
open Williams.Congruence.Slots Williams.Restriction.Truncation
open Williams.Layer Layers _root_.WilliamsSSE.Paper.Dilation Dilation.Scalar
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {M T : Type} [AddCommGroup M] [Module Z M] [AddCommGroup T] [Module Z T]
  {k c p n m N l : ℕ} {P Q L D : Matrix I I Z} {e : I ↪ ℕ}
  {a b : I → M} {u v : I → T}
variable {A B C U V : Matrix (Fin n) (Fin n) ℤ}
  {g f : Fin n → M} {z : Fin n → T} {w : ℕ}

def Vanishes (N p : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ {M : Type} [AddCommGroup M] [Module Z M] {x y : Fin n → M},
    Model (turn A) x → Model (turn A) y →
    price (SG.rule N) A A x y ∈ away p _

theorem unmoved (hn : 0 < N) (h : PrimaryZero hn p c) (u : B*U=U*B) (t : V*U=B^l)
    (x : Model (turn ((c:ℤ) • B)) g) :
    price (SG.rule N) ((c:ℤ) • B) ((c:ℤ) • B) g (Marks.cols g (cm U)) ∈ away p _ := by
  rw [dilation hn c u t (canonical _) x]
  apply h

theorem power_vanishes (hn : 0 < N) (p₀ : p ≠ 0) (r : PrimaryZero hn p (p^w))
    (C : Matrix (Fin n) (Fin n) ℤ) :
    Vanishes N p (((p^w:ℕ):ℤ) • ((p:ℤ) • C)) := by
  let B := (p:ℤ) • C
  let A := ((p^w:ℕ):ℤ) • B
  intro M _ _ g f x y
  have standard (U V : Matrix (Fin n) (Fin n) ℤ) (l : ℕ) (h : A*U=U*A) (t : V*U=A^l) :
      Model (turn A) (Marks.cols g (cm U)) ∧
      price (SG.rule N) A A g (Marks.cols g (cm U)) ∈ away p _ :=
    ⟨model_after h t x,unmoved hn r (cancel_factor (pow_ne_zero _ p₀) h) (clear t) x⟩
  have τ : tick (SG.rule N) A ∈ away p _ := by
    rw [← time x]
    exact (standard A 1 1 rfl (by rw [Matrix.one_mul,pow_one])).2
  obtain ⟨k,l,U,V,h,_,t,rfl⟩ := x.integer_pair y
  obtain ⟨b,e⟩ := standard U V l h t
  rw [price_add _ x b y,delay b]
  exact (away p _).add_mem e ((away p _).neg_mem ((away p _).nsmul_mem τ k))

theorem multiples (pp : Nat.Prime p) (u : p ≤ N) (C : Matrix (Fin n) (Fin n) ℤ) :
    Vanishes N p (((p:ℤ)^(weight p N+1)) • C) := by
  have hn : 0 < N := pp.pos.trans_le u
  have r := (criterion (hn:=hn) pp).mp ((sharp hn pp u _).mpr (dvd_refl _))
  have b : Vanishes N p (((p^weight p N:ℕ):ℤ) • ((p:ℤ) • C)) :=
    power_vanishes hn pp.ne_zero r C
  rwa [Nat.cast_pow,smul_smul,← pow_succ] at b

theorem transport {D : Matrix (Fin n) (Fin m) ℤ} {E : Matrix (Fin m) (Fin n) ℤ}
    {F : Matrix (Fin m) (Fin m) ℤ} (h : A*D=D*F) (t : F*E=E*A)
    (a : D*E=A^l) (b : E*D=F^l) (z : Vanishes N p F) : Vanishes N p A := by
  intro M _ _ g f x y
  obtain ⟨φ,rfl,i⟩ := Phase.transfer_names x y
  have s := x.transfer h t a b
  have w := Phase.names_model s i
  rw [price_neg _ y x,Phase.same_bill N φ x s y w]
  exact (away p _).neg_mem (z w s)

end WilliamsSSE.Paper.Spectral
end
