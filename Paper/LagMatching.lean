import Paper.LagReturn

/-! # Matching the saturated phases with the original nonnegative pair -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ShortLag
open Matrix Williams Williams.PositiveDelay Williams.Components
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [LinearOrder I] [LinearOrder J] [LinearOrder K]
  {A : Matrix I I ℕ} {B : Matrix J J ℕ} {C : Matrix K K ℕ}
  {U : Matrix I J ℕ} {V : Matrix J I ℕ} {X : Matrix J K ℕ} {Y : Matrix K J ℕ}
  {k q m n b t : ℕ} {p : Prop}

theorem matching (hq : 0<q) (a : Saturated (ints A^q)) (b : Saturated (ints B^q))
    (h : Lag A B U V k) :
    ∃ (r : J → Phases (ints A^q)) (Y : Matrix J I ℤ), Linear.Frame B r q ∧
      Linear.Pair A B (phase (ints A^q)) r q (ints U) Y k ∧ Good Y := by
  have e := Williams.PositiveDelay.lag_iff.mpr h
  let d := (q-1)*k
  have t : k+d = q*k := by
    unfold d
    rw [add_comm,← Nat.succ_mul,show (q-1).succ = q by omega]
  have g := ((good_ints B).pow d).mul (good_ints V)
  have w := Linear.standard a
  obtain ⟨r,c,f,x,y⟩ := match_good a b w.onto w.fills (e.common_power t) (good_ints U) g
  have q' := e.delay 0 d
  rw [pow_zero,Matrix.one_mul,zero_add,add_comm d,t] at q'
  exact ⟨r,_,⟨c,f⟩,⟨q',x,y⟩,g⟩

theorem recurrent (ra : Recurrent A) (rb : Recurrent B)
    (i : Fintype.card I ≤ n) (j : Fintype.card J ≤ n)
    (v : ∀ i j, A i j≤2^b) (w : ∀ i j, B i j≤2^b) (h : Lag A B U V k) :
    ∃ d X Y, 0<d ∧ Forms.Fits d (liveBits n b) ∧ Lag A B X Y d ∧
      (Realizes A B U → Realizes A B X) := by
  have a := saturation i ra
  have r : 0<Linear.period n := Nat.mul_pos (Nat.factorial_pos _) (Nat.succ_pos _)
  obtain ⟨l,Y,f,u,g⟩ := matching r a (saturation j rb) h
  have m := (Fintype.card_le_of_surjective _ (Linear.standard a).onto).trans i
  obtain ⟨s,s₀,n₀,d,X,Z,t,t₁,t₂,v₀,v₁,v₂,c⟩ :=
    StableOrder.rational_lag (Linear.standard a) f r (period_size n) v w u (good_ints U) g ra
  rw [Fintype.card_sum] at t v₁
  exact ⟨d,X,Z,v₀,uniform i j m t t₁ t₂ v₁,v₂,fun p => c (Linear.natural_iff.mpr p)⟩

end WilliamsSSE.Paper.ShortLag
end
