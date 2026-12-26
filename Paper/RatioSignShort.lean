import Paper.LagMatching

/-! # Shortening a walk at its starting vertex -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.RatioSign
open Matrix Williams Williams.PositiveDelay
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {C : Matrix I I ℤ} {D : Matrix J J ℤ} {Z : Matrix I J ℤ} {V : Matrix J I ℤ}
  {m n d u v q k l : ℕ}

theorem cycle (hc : Good C) (r : Recurrent C) (i : I) :
    ∃ p : ℕ, 0 < p ∧ p ≤ Fintype.card I ∧ 0 < (C^p) i i := by
  obtain ⟨s,hs,he⟩ := r i
  have ex : ∃ k < Fintype.card I, 0 < (C ^ k * C) i i := by
    by_contra! hx
    have hu := initial_zero (C := C) (Z := C) i i
      (fun a ha => le_antisymm (hx a ha) ((hc.pow a).mul hc i i)) (s-1)
    rw [← pow_succ, Nat.sub_add_cancel hs] at hu
    omega
  obtain ⟨k,hk,ht⟩ := ex
  exact ⟨k+1,Nat.succ_pos _,hk,by rwa [pow_succ]⟩

theorem from_loop (hc : Good C) (e : Fintype.card I ≤ n) (i j : I)
    (r : 0 < C i i) (h : 0 < (C^m) i j) : 0 < (C^n) i j := by
  have ex : ∃ k < Fintype.card I, 0 < (C ^ k) i j := by
    by_contra! hx
    have hu := initial_zero (C := C) (Z := 1) i j (by
      intro a ha
      rw [Matrix.mul_one]
      exact le_antisymm (hx a ha) (hc.pow a i j)) m
    rw [Matrix.mul_one] at hu
    omega
  obtain ⟨k,hk,ht⟩ := ex
  have hv := (hc.pow (n-k)).pos_mul (hc.pow k) i j i (return_power hc i r _) ht
  rwa [← pow_add,Nat.sub_add_cancel (by omega)] at hv

theorem overlap (hc : Good C) (r : Recurrent C) (e : Fintype.card I ≤ n) (i i' : I)
    (a : 0 < (C ^ Linear.period n) i' i) :
    ∃ t : ℕ, t ≤ n*n ∧ t ≤ Linear.period n ∧ ∀ j, 0 < (C^t) i j → 0 < (C^t) i' j := by
  obtain ⟨p,hp,b,g⟩ := cycle hc r i'
  have z := b.trans e
  obtain ⟨u,w⟩ := Nat.dvd_factorial hp (z.trans (Nat.le_succ _))
  have eq : Linear.period n = p * (u * (n+1)) := by
    rw [Linear.period,w,Nat.mul_assoc]
  have t : p*n ≤ Linear.period n := by
    apply Nat.mul_le_mul _ (Nat.le_succ _)
    exact Nat.le_of_dvd (Nat.factorial_pos _) (Nat.dvd_factorial hp (by omega))
  refine ⟨p*n,Nat.mul_le_mul_right _ z,t,fun j v => ?_⟩
  have h := (hc.pow _).pos_mul (hc.pow _) i' j i a v
  rw [← pow_add,eq,← Nat.mul_add,pow_mul] at h
  rw [pow_mul]
  exact from_loop (hc.pow _) e i' j g h

end WilliamsSSE.Paper.RatioSign
