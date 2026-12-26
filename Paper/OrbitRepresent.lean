import Paper.OrbitHeight

/-! # Representing an algebraic value on a fixed eigenline -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Matrix Finset
variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
  {d k m n r i j : ℕ} {a b z : ℂ}
  {V W : Matrix I I ℂ} {M P : Matrix I I ℤ}
  {x y : I → ℂ} {u v : J → ℂ}

def Rep (x : I → ℂ) (a : ℂ) (m : ℕ) := ∃ M, Height M m ∧ liftInt M *ᵥ x = a • x

theorem Rep.up (p : Rep x a m) (t : m ≤ n) : Rep x a n := by
  obtain ⟨M,h,w⟩ := p
  exact ⟨M,h.enlarge t,w⟩

theorem Rep.high (p : Rep x a m) (t : x ≠ 0) : ‖a‖ ≤ radius (Fintype.card I) m := by
  obtain ⟨M,h,w⟩ := p
  rw [radius,Nat.cast_add,Nat.cast_one,Nat.cast_mul]
  exact (spectral_upper t w h.complex).trans (le_add_of_nonneg_left zero_le_one)

theorem Rep.low (p : Rep x a m) (t : x ≠ 0) (nz : a ≠ 0) :
    1 ≤ reciprocal (Fintype.card I) m * ‖a‖ := by
  obtain ⟨M,h,w⟩ := p
  exact lower h t w nz

omit [Fintype I] in
theorem lift_add (M P : Matrix I I ℤ) : liftInt (M+P) = liftInt M + liftInt P := by
  ext
  simp [liftInt]

omit [Fintype I] in
theorem lift_sub (M P : Matrix I I ℤ) : liftInt (M-P) = liftInt M - liftInt P := by
  ext
  simp [liftInt]

theorem Rep.add (p : Rep x a m) (q : Rep x b n) : Rep x (a+b) (m+n) := by
  obtain ⟨M,h,w⟩ := p
  obtain ⟨P,t,r⟩ := q
  exact ⟨M+P,h.add t,by rw [lift_add,add_mulVec,w,r,add_smul]⟩

theorem Rep.sub (p : Rep x a m) (q : Rep x b n) : Rep x (a-b) (m+n) := by
  obtain ⟨M,h,w⟩ := p
  obtain ⟨P,t,r⟩ := q
  exact ⟨M-P,h.sub t,by rw [lift_sub,sub_mulVec,w,r,sub_smul]⟩

theorem lift_mul (M P : Matrix I I ℤ) : liftInt (M*P) = liftInt M * liftInt P := Matrix.map_mul

theorem Rep.mul (p : Rep x a m) (q : Rep x b n) :
    Rep x (a*b) (Fintype.card I*m*n) := by
  obtain ⟨M,h,w⟩ := p
  obtain ⟨P,t,r⟩ := q
  exact ⟨M*P,h.mul t,by rw [lift_mul,← mulVec_mulVec,r,mulVec_smul,w,smul_smul,mul_comm b]⟩

theorem Rep.integer (x : I → ℂ) (z : ℤ) (p : z.natAbs ≤ m) : Rep x (z:ℂ) m := by
  classical
  let M : Matrix I I ℤ := diagonal (fun _ => z)
  refine ⟨M,?_,?_⟩
  · intro i j
    by_cases t : i = j
    · simpa [M,t] using p
    simp [M,diagonal_apply_ne _ t]
  have s : liftInt M = (z:ℂ) • (1 : Matrix I I ℂ) := by
    ext i j
    by_cases t : i = j <;> simp [t,liftInt,M,one_apply]
  rw [s,smul_mulVec,one_mulVec]

end WilliamsSSE.Paper.Orbit
end
