import Paper.SpectralPower

/-! # The same integral matrix acts on the two stationary modules -/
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

theorem dilation (hn : 0 < N) (c : ℕ) (h : A*U=U*A) (t : V*U=A^l)
    (q : Model (turn A) z) (a : Model (turn ((c:ℤ) • A)) g) :
    price (SG.rule N) ((c:ℤ) • A) ((c:ℤ) • A) g (Marks.cols g (cm U)) =
      action hn c (price (SG.rule N) A A z (Marks.cols z (cm U))) := by
  have y := scale_inverse c h t a
  have y' : Model (turn ((c:ℤ) • A)) (Marks.cols g ((substY c).mapMatrix (cm U))) := by
    rw [subst_constant]
    exact y
  have u := block_price hn c (commute h) (delayed t) rfl (subst_turn _ _) q a
    (model_after h t q) y'
  rw [subst_constant] at u
  exact u

theorem delay (x : Model (turn A) g) (k N : ℕ) :
    price (SG.rule N) A A g ((X:Z)^k • g)= -(k • tick (SG.rule N) A) := by
  have q : Charge (SG.rule N) A A g ((X:Z)^k • g) (-(k • tick (SG.rule N) A)) := by
    refine ⟨k,1,?_,?_⟩
    · rw [neg_add_cancel]
      exact .nil _
    rw [cm,Matrix.map_one _ (map_zero _) (map_one _),cols_id]
  exact q.price_eq x

theorem time (x : Model (turn A) g) (N : ℕ) :
    price (SG.rule N) A A g (Marks.cols g (cm A))=tick (SG.rule N) A := by
  have q : Charge (SG.rule N) A A g (Marks.cols g (cm A)) (tick (SG.rule N) A) := by
    refine ⟨0,A,?_,by rw [pow_zero,one_smul]⟩
    rw [zero_smul,add_zero]
    exact Signed.Chain.step (P:=A) (Q:=1) (Matrix.mul_one _).symm (Matrix.one_mul _).symm
  exact q.price_eq x

theorem cancel_factor (hc : c ≠ 0) (h : ((c:ℤ) • B)*U=U*((c:ℤ) • B)) :
    B*U=U*B := by
  rw [Matrix.smul_mul,Matrix.mul_smul] at h
  apply Matrix.ext
  intro i j
  exact mul_left_cancel₀ (show (c:ℤ) ≠ 0 by exact_mod_cast hc) (congrFun (congrFun h i) j)

theorem clear (t : V*U = (((p^w:ℕ):ℤ) • ((p:ℤ) • C))^l) :
    (C^(w*l) * V) * U = ((p:ℤ) • C) ^ ((w+1)*l) := by
  rw [Matrix.mul_assoc,t,Nat.cast_pow,smul_smul,← pow_succ,smul_pow,Matrix.mul_smul,
    ← pow_mul,← pow_add,smul_pow,add_mul,one_mul]

end WilliamsSSE.Paper.Spectral
end
