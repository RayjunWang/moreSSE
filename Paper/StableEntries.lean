import Paper.StableTable

/-! # The observation and the two projected idempotents -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.StableOrder
open Module WilliamsSSE.Order WilliamsSSE.Filtered Williams.PositiveDelay
variable {J Z : Type} [Fintype J] [DecidableEq J] [PartialOrder Z]
  {A : Matrix J J ℤ} {l : J → Z} {n m q k : ℕ}
open WilliamsSSE.Lattice
open WilliamsSSE.Linear (Height)
variable {a : Gauge (Matrix J J ℚ)} {u d v r H : ℕ}
variable {t P : algebra A l} {Y : Matrix J J ℤ}
  {g : Gauge (algebra A l)} {o : Basis (Fin m) ℚ (algebra A l)}
  {x y : algebra A l} {X : Matrix J J ℤ} {b : ℕ}

theorem entries (P : algebra A l) (hd : 0<d)
    (m : up Y=d • P.val) (k : Height Y (2^v)) {W : Fin b → Matrix J J ℤ}
    {o : Basis (Fin b) ℚ (algebra A l)}
    (t : ∀ i, up (W i)=(d:ℚ) • (o i).val) (c : ∀ i, Height (W i) (2^r)) :
    Corner.Entries o (watch (marks A l) P) (mulBits (Fintype.card J) v r) := by
  refine ⟨(d:ℚ)*d,by positivity,fun i => Y*W i,fun i => ?_,fun i j k' => ?_⟩
  · change up _=((d:ℚ)*d) • (P.val*(o i).val)
    rw [map_mul,m,t i,smul_mul_assoc,mul_smul_comm,← Nat.cast_smul_eq_nsmul ℚ d,mul_smul]
  · have z := multiply k (c i) j k'
    rw [← Int.natCast_natAbs] at z
    exact_mod_cast z

theorem projector (p : Projection t P n) (h : Peak a entry)
    (s : ∀ x, g x=(d:ℚ)*a x.val)
    (z : discrete (adjoin (embed A l).range p).toAddSubgroup g)
    (w : SmallBasis (adjoin (embed A l).range p).toAddSubgroup g H o)
    (u : Forms.Fits H r) (c : up Y=d • P.val) (k : Height Y (2^v))
    (U : ring A l) (b : Height U.val 1) :
    Corner.limited o (2^coeffBits m r (mulBits (Fintype.card J) v 0)) (P*embed A l U) := by
  have t : up (Y*U.val)=(d:ℚ) • (P*embed A l U).val := by
    change up _=(d:ℚ) • (P.val*up U.val)
    rw [map_mul,c,smul_mul_assoc,Nat.cast_smul_eq_nsmul]
  have j := (reads s t).trans_le ((height h).mpr (multiply k (b:=0) b))
  exact coefficients z w u j le_rfl

end WilliamsSSE.Paper.StableOrder
end
