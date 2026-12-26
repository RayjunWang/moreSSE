import Paper.CornerResidue

/-! # A clock exponent linear in the bit length of the denominator -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order WilliamsSSE.Lattice Module Matrix
variable {E : Type} [Ring E] [Algebra ℚ E] {Λ : Subring E}
  {e f g x y z t : E} {n s d k : ℕ} {o : Basis (Fin s) ℚ E}
  {b : Basis (Fin n) ℚ (part e)} {c : Basis (Fin n) ℚ (part f)}
  {X Y : Forms.Tuple (Option (Fin s)) n} {P Q : Local.Mat n}
variable {m : ℤ} {q : ℕ}

theorem scaled_mem (h : x ∈ Λ) (m : ℤ) : (m:ℚ) • x ∈ Λ := by
  rw [Int.cast_smul_eq_zsmul]
  exact Λ.toAddSubgroup.zsmul_mem h m

theorem mod_zero (u : Forms.Integral Λ.toAddSubgroup o) (h : m ≠ 0)
    (p : (m:ℚ) • x ∈ Λ) : residue m.natAbs o ((m:ℚ) • x) = 0 ↔ x ∈ Λ := by
  have t (i : Fin s) :
      (entry o ((m:ℚ) • x) i:ℚ) = (m:ℚ)*o.repr x i := by
    rw [entry_eq u p,map_smul,Finsupp.smul_apply,smul_eq_mul]
  have e (i : Fin s) : residue m.natAbs o ((m:ℚ) • x) i = 0 ↔
      ∃ w : ℤ, o.repr x i=w := by
    rw [residue,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_natAbs,abs_dvd]
    constructor
    · rintro ⟨w,g⟩
      refine ⟨w,mul_left_cancel₀ (by exact_mod_cast h : (m:ℚ) ≠ 0) ?_⟩
      rw [← t,g,Int.cast_mul]
    rintro ⟨w,g⟩
    refine ⟨w,Int.cast_injective (α:=ℚ) ?_⟩
    rw [t,g,Int.cast_mul]
  exact ⟨fun a => Local.point u (fun i => (e i).mp (congrFun a i)),
    fun a => funext fun i => (e i).mpr (u.2 x a i)⟩

theorem clears_by (u : Forms.Integral Λ.toAddSubgroup o) (a : z ∈ Λ)
    (h : m ≠ 0) (p : (m:ℚ) • x ∈ Λ) (v : Inside Λ z x)
    (l : s * Nat.clog 2 m.natAbs ≤ k) : z^k*x ∈ Λ := by
  let _ : NeZero m.natAbs := ⟨by omega⟩
  have w (j : ℕ) :
      (actionMod m.natAbs o z)^[j] (residue m.natAbs o ((m:ℚ) • x)) = 0 ↔ z^j*x ∈ Λ := by
    have t := Λ.mul_mem (Λ.pow_mem a j) p
    rw [mul_smul_comm] at t
    rw [mod_iter u a p,mul_smul_comm,mod_zero u h t]
  obtain ⟨j,t⟩ := v
  exact (w k).mp (Growth.denominator l _ j _ ((w j).mpr t))

end WilliamsSSE.Paper.Corner
end
