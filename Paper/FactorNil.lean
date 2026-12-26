import Paper.FactorRecover
import Paper.FactorRows

/-! # A compact companion of a unimodular polynomial has zero power in its dimension -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Factorial
open Williams WilliamsSSE.Bridge Polynomial
open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Symbols
variable {N n j m k : ℕ} {u v z : Z} {R : Type} [CommRing R]
variable (a : SG.Vector N)
open Williams.PositiveDelay
variable {i d h : ℕ}

open Matrix Williams.StationaryTriangles
variable {M : Type} [AddCommGroup M] [Module Z M]
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {K : Type} [Semiring K]

open Elementary
variable {P : Matrix I I Z} {G : ℕ → Matrix I I ℤ} {g : Deck m I → M}

theorem nil_exists (h : Delay.Fits (m+1) P) (e : ∀ n, G n = -layer P (n+1))
    (u : P.det = 1) : ∃ k : ℕ, compact m G ^ k = 0 := by
  let T := turn (compact m G)
  have d := canonical T
  have z : baseRow (generators T) = 0 := by
    have b := recover h e d.kills
    have s : P * P.adjugate = 1 := by rw [mul_adjugate,u,one_smul]
    rw [← cols_id (baseRow (generators T)),← s,cols_mul,b]
    funext i
    simp [Marks.cols,Marks.ev]
  have w : generators T = 0 := by
    funext ⟨i,j⟩
    rw [← forced d.kills i j,z,Pi.zero_apply,smul_zero,Pi.zero_apply]
  have r : Marks.cols (generators T) (cm (1 : Matrix (Deck m I) (Deck m I) ℤ)) =
      Marks.cols (generators T) (cm (0 : Matrix (Deck m I) (Deck m I) ℤ)) := by
    rw [w]
    funext i
    simp [Marks.cols,Marks.ev]
  obtain ⟨k,t⟩ := d.each r
  exact ⟨k,by simpa using t⟩

theorem nil_bound {A : Matrix I I ℤ} (h : A^k = 0) : A^Fintype.card I = 0 := by
  let φ : Matrix I I ℤ →+* Matrix I I ℚ := (Int.castRingHom ℚ).mapMatrix
  let B := φ A
  have e : B ^ k = 0 := by rw [show B = φ A from rfl,← map_pow,h,map_zero]
  have q : B^Fintype.card I = 0 := by
    apply Matrix.toLin'.injective
    rw [map_zero,Matrix.toLin'_pow]
    apply LinearMap.ext
    intro v
    have p : v ∈ LinearMap.ker ((Matrix.toLin' B)^k) := by
      rw [LinearMap.mem_ker,← Matrix.toLin'_pow,e,map_zero]
      rfl
    have t := Module.End.ker_pow_le_ker_pow_finrank (Matrix.toLin' B) k p
    rw [Module.finrank_pi,LinearMap.mem_ker] at t
    exact t
  rw [show B = φ A from rfl,← map_pow] at q
  ext i j
  have t : ((A^Fintype.card I) i j : ℚ) = 0 := congrFun (congrFun q i) j
  exact_mod_cast t

theorem pair_fits (hn : 0 < N) : Delay.Fits (span N+1) (pair a) := by
  refine ⟨initial (Nat.succ_pos _) (pair_low a),?_⟩
  intro n h
  rw [order hn] at h
  exact Matrix.ext fun i j => coeff_eq_zero_of_natDegree_lt
    ((pair_size a hn i j).1.trans_lt h)

theorem vanished (hn : 0 < N) : compact (span N) (signed a) ^ (2*(span N+1)) = 0 := by
  obtain ⟨k,t⟩ := nil_exists (G:=signed a) (pair_fits a hn) (fun _ => rfl) (pair_lift a).det
  simpa [Deck,Nat.mul_comm] using nil_bound t

end WilliamsSSE.Paper.Factorial
end
