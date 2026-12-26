import Paper.TriangleFinish
import Paper.ResidueTop

/-! # Product rule and evaluation on powers in relative coordinates -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Residues
open Williams Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Symbols Layers Matrix Finset
open scoped Fin.CommRing Fin.NatCast
variable {N d m n j p q k s r : ℕ} {R : Type} [CommRing R]
    {x y z t a b : RingAt N} {h : 0 < N}

theorem digit_product (u : Permitted h a (x*y)) :
    digit h a (x*y) = digit h (a*x) y + digit h (y*a) x := by
  let r := Residues.inv a (x*y)
  have g : (1-a*(x*y))*r=1 := u.unit
  have e : Permitted h (a*x) y := by rw [Permitted,mul_assoc];exact u
  have z : Permitted h (y*a) x := by rw [Permitted,show y*a*x=a*(x*y) by ring];exact u
  obtain ⟨l,m⟩ := TriangleSymbol.factor g
  apply Residues.ext (h:=h)
  rw [read u g,TriangleSymbol.product g,neg_add,encode_add,Subgroup.coe_mul,read e l,read z m]

theorem digit_power (h : 0 < N) (x : RingAt N) (k : ℕ) :
    digit h x (tau N^(k+1)) = (k+1) • digit h (x*tau N^k) (tau N) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ _ (k+1),digit_product (by simp [Permitted,aug_zero]),ih,
      show tau N*x*tau N^k=x*tau N^(k+1) by rw [pow_succ];ring,
      succ_nsmul _ (k+1),add_comm]
 
theorem monomials (h : 0 < N) (u : 0 < n) (k : ℕ) :
    digit h (tau N^n) (tau N^(k+1)) = (k+1) • SG.rotation N (n+k+1) 1 := by
  rw [digit_power,← pow_add,Residues.basis h _ (by omega)]

theorem too_high (h : 0 < N) (x : RingAt N)
    (g : tau N^n ∣ x) (e : N ≤ n+k) :
    digit h x (tau N^(k+1)) = 0 := by
  obtain ⟨a,rfl⟩ := g
  rw [digit_power,mul_right_comm,← pow_add,pow_eq_zero_of_le e (tau_nil _),
    zero_mul,digit_zero,smul_zero]

end WilliamsSSE.Paper.Residues
end
