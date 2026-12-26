import Paper.TimeEulerPart

/-! # An integral division lemma for the deformed group law -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
open Williams.Restriction.Truncation Williams.Layer Residues Matrix Finset
open Euler
variable {N M k l : ℕ} {y : A N} {a₀ b₀ : Part y}

theorem part_power_aux (a : Part y) (d : 0 < k) (g : k+l ≥ N+1)
    (z : (M : A N)^2 * T N^k ∣ a.val) : ∃ b : Part y, a = M • b := by
  induction l generalizing k a with
  | zero =>
    have e : T N^k = 0 := pow_eq_zero_of_le (show N+1≤k by omega) (tau_nil _)
    rw [e,mul_zero,zero_dvd_iff] at z
    exact ⟨0,by rw [smul_zero];exact Euler.Part.ext z⟩
  | succ l ih =>
    obtain ⟨w,e⟩ := z
    let b : Part y := ⟨(M : A N)*T N^k*w,by
      rw [map_mul,map_mul,map_pow,ev,T,aug_zero,zero_pow d.ne',mul_zero,zero_mul]⟩
    have r : (M : A N)^2 * T N^(k+1) ∣ (a-M • b).val := by
      rw [part_sub,e]
      nth_rw 2 [part_copies]
      obtain ⟨u,p⟩ := quadratic b.val y M
      rw [p]
      refine ⟨-(T N^(k-1)*w^2*y*u*inv (M • b).val y),?_⟩
      have q : T N^k * T N^k = T N^(k+1)*T N^(k-1) := by
        rw [← pow_add,← pow_add,show k+1+(k-1)=k+k by omega]
      change inv (M • b).val y *
        ((M:A N)^2*T N^k*w - ((M:A N)*((M:A N)*T N^k*w) +
        ((M:A N)*T N^k*w)^2*y*u)) = _
      linear_combination -(M:A N)^2*w^2*y*u*inv (M • b).val y * q
    obtain ⟨c,p⟩ := ih _ (Nat.succ_pos _) (by omega) r
    exact ⟨c+b,by rw [smul_add,← p,sub_add_cancel]⟩

theorem part_power (a : Part y) (z : High (N+1) a.val) :
    ∃ b : Part y, a = (N+1).factorial • b := by
  obtain ⟨u,v,e⟩ := z
  rw [tau_nil,zero_mul,add_zero] at e
  have f := a.clean
  have h : (cap (N+1) : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (cap_pos _).ne'
  rw [e,map_mul,map_natCast] at f
  obtain ⟨w,p⟩ := (aug_ideal _ u).mp ((mul_eq_zero.mp f).resolve_left h)
  apply part_power_aux (k:=1) (l:=N) a (by decide) (by omega)
  exact ⟨w,by rw [e,p,cap,pow_one,Nat.cast_mul,pow_two,T];ring⟩

end WilliamsSSE.Paper.Fast
end
