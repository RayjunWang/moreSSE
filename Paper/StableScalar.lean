import Paper.StableLiftTime

/-! # A denominator for the clock independent of the common period -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.StableOrder
open Module WilliamsSSE.Order WilliamsSSE.Filtered Williams.PositiveDelay
variable {J Z : Type} [Fintype J] [DecidableEq J] [PartialOrder Z]
  {A : Matrix J J ℤ} {l : J → Z} {n m q k : ℕ}

variable {P : algebra A l} {h : Allowed l l (A^q)} {d : ℕ}

theorem integral_iff {x : algebra A l} :
    x ∈ (embed A l).range ↔ ∃ Y : Matrix J J ℤ, up Y=x.val := by
  constructor
  · rintro ⟨Y,rfl⟩
    exact ⟨Y.val,rfl⟩
  rintro ⟨Y,t⟩
  have p : Y ∈ ring A l := by
    change up Y ∈ algebra A l
    rw [t]
    exact x.property
  exact ⟨⟨Y,p⟩,Subtype.ext t⟩

def exponent (J : Type) [Fintype J] := length J+length J+1

theorem Projection.step_inverse (p : Projection (period h) P (length J)) (u : 0<q)
    {Y : Matrix J J ℤ} (w : A^exponent J*Y*A^exponent J=d • (A^exponent J)) :
    ∃ H : Matrix J J ℤ, up A*up H=d • P.val ∧ P.val*up H=up H ∧
      H=A^length J*Y*A^length J := by
  have v := p.matrix u
  have b := congrArg up w
  rw [map_mul,map_mul,map_pow,map_nsmul,map_pow] at b
  have r : finrank ℚ (Matrix J J ℚ) ≤ length J := by rw [Filtered.rank];exact Nat.le_succ _
  refine ⟨_,?_,?_,rfl⟩
  · rw [map_mul,map_mul,map_pow]
    exact v.step r b
  rw [map_mul,map_mul,map_pow,← mul_assoc,← mul_assoc,v.fixed]

theorem Projection.denominator (p : Projection (period h) P (length J)) (u : 0<q)
    {Y : Matrix J J ℤ} (w : A^exponent J*Y*A^exponent J=d • (A^exponent J)) :
    ∃ v ∈ adjoin (embed A l).range p, clock (period h) P*v=d^q • (1:algebra A l) := by
  obtain ⟨H,v,b,_⟩ := p.step_inverse u w
  cases q with
  | zero => omega
  | succ k =>
    have z : (period h).val*up (H^(k+1))=d^(k+1) • P.val := by
      rw [period_val,map_pow];exact step_power v b k
    have j : P.val*up (H^(k+1))=up (H^(k+1)) := by rw [map_pow,pow_succ',← mul_assoc,b]
    obtain ⟨X,e,g,t⟩ := p.integral_inverse (marks A l).toRingHom j z
    exact p.scalar (integral_iff.mpr ⟨_,e.symm⟩) g t

end WilliamsSSE.Paper.StableOrder
end
