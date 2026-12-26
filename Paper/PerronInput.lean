import Paper.PerronScale

/-! # Integer observations for the Perron functional on a restricted orbit -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PerronTest
open Matrix Finset _root_.WilliamsSSE.Paper.Oscillation Perron
open _root_.WilliamsSSE.Paper.Orbit
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A : Matrix I I ℕ} {x y w : I → ℝ} {r : ℝ} {i : I}
  {a b h t q k m n d e : ℕ}
  {D : ℕ} {u : ℤ} {y' : I → ℤ}
  {B : Matrix J J ℕ} {ι : I → J} {z : J → ℤ} {L N c : ℕ}
open WilliamsSSE.Paper.Forms (Fits count oneBit twoBit)

theorem scaled_identity (p : Normal A r w x i) (b : t ≤ L) (B : Matrix J J ℕ)
    (z : J → ℤ) (ι : I → J) :
    (scaleReal A r L:ℂ) * complexify (scalarSeq B z ι w r) t =
      (r:ℂ)^(L-t) * (gain A r * (w ⬝ᵥ fun i => ((shifted B z t ∘ ι) i:ℝ)) : ℝ) := by
  have l : r^L * r⁻¹^t = r^(L-t) := by
    have a : 0 < r := zero_lt_one.trans_le p.weight.rate
    rw [← pow_sub_mul_pow r b,inv_pow,mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ a.ne'),mul_one]
  have v : (fun i => ((shifted B z t ∘ ι) i:ℝ)) = phaseAt B z ι t :=
    funext fun i => shifted_real B z t (ι i)
  rw [complexify,scalarSeq,scaleReal,v,← Complex.ofReal_mul,
    ← Complex.ofReal_pow,← Complex.ofReal_mul,← l]
  congr 1
  ring

theorem approx_input (p : Normal A r w x i) (g : Approx (line x) h D r u 1 D)
    (v : ∀ i j, A i j ≤ m) (b : t ≤ L) (w' : ∀ i, (shifted B z t (ι i)).natAbs ≤ n) :
    Approx (line x) h D ((scaleReal A r L:ℂ) * complexify (scalarSeq B z ι w r) t)
      (scalarData A h u B z ι L t) (L+2*Fintype.card I) (scaleSize (Fintype.card I) D m n L) := by
  have c : 1 ≤ D := by
    have f := g.exact_size
    rw [Complex.norm_real,Real.norm_eq_abs] at f
    exact_mod_cast p.weight.rate.trans ((le_abs_self _).trans f)
  have a := (g.pow (L-t)).up (Nat.pow_le_pow_right (by
    exact one_le_mul_of_one_le_of_one_le (by omega) c) (Nat.sub_le L t))
  rw [one_mul] at a
  have d := (approx_dot p g v (y':=shifted B z t ∘ ι) (n:=n) w').up
    (Nat.le_add_left _ (rowHeight (Fintype.card I) D m))
  have j := (a.mul d).rescale t
  rw [show L-t+2*Fintype.card I+t=L+2*Fintype.card I by omega] at j
  rw [scaled_identity p b]
  exact j

theorem samples (p : Normal A r w x i) (g : Approx (line x) h D r u 1 D)
    (v : ∀ i j, A i j ≤ m) (y : ∀ i j, 0 < (A^q) i j) (ι : I → J)
    (a' : ∀ i j, B i j ≤ 2^a) (b' : ∀ i, (z i).natAbs ≤ 2^b) :
    let N := Fintype.card J
    Observed (line x) h D N (2*N+2*Fintype.card I)
      (scaleSize (Fintype.card I) D m (2^rangeCost N a b (2*N)) (2*N))
      (scalarSeq B z ι w r) (scaleReal A r (2*N)) (scaleInt A h u (2*N))
        (scalarData A h u B z ι (2*N)) :=
  ⟨scale_ne p y _,approx_scale g v _ _,
    fun _ l => approx_input p g v l (fun i => shifted_size l a' b' (ι i))⟩

end WilliamsSSE.Paper.PerronTest
end
