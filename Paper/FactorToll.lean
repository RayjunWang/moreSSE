import Paper.FactorPrecision

/-! # Reading the corrected lift on the original endpoints -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Factorial
open Williams WilliamsSSE.Bridge Polynomial
open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Symbols
variable {N n j m k : ℕ} {u v z : Z} {R : Type} [CommRing R]
variable (a : SG.Vector N)
open Williams.Congruence Matrix
variable {I : Type} [Fintype I] [DecidableEq I] {A B : Matrix I I Z}
  {s : Finset (I × I)} {i j : I}

open Williams.StationaryTriangles Filter
open WilliamsSSE.Delay WilliamsSSE.Detection
variable {e : I ↪ ℕ} {v₀ : St (RingAt k)} {M : Type} [AddCommGroup M] [Module Z M]
  {P Q : Matrix I I Z} {g y : I → M}

theorem initial (hk : 0 < k) (u : (reduce k).mapMatrix A = 1) :
    Elementary.layer A 0 = 1 := by
  ext i j
  have z : reduce k (A i j) = (1:Matrix I I (RingAt k)) i j := congrFun (congrFun u i) j
  have t := congrArg (Truncation.aug hk) z
  rw [aug_reduce] at t
  simpa [Elementary.layer,coeff_zero_eq_eval_zero,one_apply,apply_ite (Truncation.aug hk)] using t

theorem initial_mul (a : Elementary.layer A 0 = 1) (b : Elementary.layer B 0 = 1) :
    Elementary.layer (A*B) 0 = 1 := by
  change Elementary.aug.mapMatrix A = 1 at a
  change Elementary.aug.mapMatrix B = 1 at b
  change Elementary.aug.mapMatrix (A*B) = 1
  rw [map_mul,a,b,mul_one]

theorem toll (hn : 0 < N) (h : N < k) (u : Saturation.Lift e v₀ A)
    (r : Relative (Truncation.aug (show 0<k by omega)) v₀) (l : Clean k ∅ A)
    (p₀ : Elementary.layer P 0 = 1) (p₁ : Model P g) (q₁ : Model Q y)
    (z : A*P = Q) (d : Marks.cols y A = g) :
    ∀ᶠ H : ℕ in atTop, ∀ {m : ℕ} (o : Fin m ≃ Site H I),
      (Layers.encode hn (Stack.toll N o P Q g y)).val = push (downgrade h.le) v₀ := by
  have q₀ : Elementary.layer Q 0 = 1 := z ▸ initial_mul (initial (by omega) l.1) p₀
  obtain ⟨B,b,v,t,ρ,f⟩ := high_lift (by omega) u r l
  have bw := Saturation.Lift.deep e b
  have i := initial (show 0 < k by omega) (bw.low (map_one _))
  have j := initial_mul i q₀
  have id := Saturation.Lift.identity e (k+k)
  obtain ⟨s₁,δ⟩ := Saturation.model_after q₁ bw.det (det_one (n:=I) (R:=Z))
    (show B*Q = B*Q*1 by rw [Matrix.mul_one])
  obtain ⟨T,φ⟩ := Saturation.pay (by omega) ρ t id p₀
    (show B*A*P = B*Q*1 by rw [Matrix.mul_one,Matrix.mul_assoc,z])
    (show Marks.cols (Marks.cols y B.adjugate) (B*A) = g by rw [cols_mul,δ,d])
  have s := Layers.compare_any hn h p₀ j p₁ s₁ T
  have w := Delay.vanishing h q₀ j q₁ s₁
    ⟨B,1,b,.empty,by rw [Matrix.mul_one],δ⟩
  obtain ⟨n₁,x₁⟩ := Delay.fits p₀
  obtain ⟨n₂,x₂⟩ := Delay.fits q₀
  obtain ⟨n₃,x₃⟩ := Delay.fits j
  filter_upwards [s,w,eventually_ge_atTop n₁,eventually_ge_atTop n₂,eventually_ge_atTop n₃]
    with H γ θ l₁ l₂ l₃
  intro m o
  have c : Stack.toll N o Q (B*Q) y (Marks.cols y B.adjugate) = 0 := θ o
  have a := γ o
  rw [Detection.toll_sub N o (x₁.mono l₁) (x₂.mono l₂) (x₃.mono l₃) p₁ q₁ s₁,
    c,add_zero,φ,f h.le] at a
  exact a

theorem triple_toll (hn : 0 < N) {P Q : M3} {g y : Slot → M}
    (p₀ : Elementary.layer P 0 = 1) (p₁ : Model P g) (q₁ : Model Q y)
    (z : triple a * P = Q) (d : Marks.cols y (triple a) = g) :
    ∀ᶠ H : ℕ in atTop, ∀ {m : ℕ} (o : Fin m ≃ Site H Slot),
      Stack.toll N o P Q g y = a := by
  filter_upwards [toll hn (Nat.lt_succ_self N) (triple_lift a)
    (relative (Nat.succ_pos _) _) (clean a) p₀ p₁ q₁ z d] with H t
  intro m o
  apply (Layers.encode_bijective hn).1
  apply Subtype.ext
  rw [t o,lower,x_price]

end WilliamsSSE.Paper.Factorial
end
