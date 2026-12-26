import Paper.ForwardCompanion

/-! # The pivot formula for the inverse column arrow -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Forward
open Williams Williams.PositiveDelay Williams.StationaryTriangles Williams.Components
open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open WilliamsSSE.Bridge Matrix Polynomial
open WilliamsSSE.Signed (Mat)
open Orbits Periods Transport Locality
variable {M : Type} [AddCommGroup M] [Module Z M]
  {m d n N k K : ℕ} {E : Mat m m} {J : Mat d d}
  {P Q : Matrix (Fin n) (Fin n) Z} {a b : Fin n → M} {e : Fin n ↪ ℕ}
  {a₀ : Fin m → M} {b₀ : Fin d → M} {π : Plan.Match N E J}
  {H l : ℕ} {v w : SG.Vector N}

variable {h : 0 < N}

theorem pivot_symbol (p : Transport.Path h M (ints E) (ints J) a₀ b₀ v w) :
    omegaClass h (stationary p.models.1 p.models.2) =
      QuotientAddGroup.mk (symbols h w) := by
  rw [omegaClass,Obstruction.omegaClass,← price_eq_vector,p.sg]
  rfl

theorem pivot (p : Transport.Path h M (ints E) (ints J) a₀ b₀ v w) :
    omegaClass h (stationary p.models.1 p.models.2) =
      QuotientAddGroup.mk (symbols h (Transport.endpoint h E - Transport.endpoint h J + v)) := by
  rw [pivot_symbol p,← sub_eq_zero,← QuotientAddGroup.mk_sub,
    QuotientAddGroup.eq_zero_iff,symbols,symbols,← map_sub,Obstruction.read_mem]
  rw [neg_sub_neg]
  exact evaluation p

theorem prescribed_inverse (p : Transport.Path h M (ints E) (ints J) a₀ b₀ v w)
    (q : Plan.Match N J E) :
    delta h (stationary p.models.1 p.models.2) q =
      symbols h ((SG.plan N).value q + w) := by
  unfold delta Obstruction.delta
  erw [Plan.value_inverse (SG.plan N) q,← price_eq_vector,p.sg]
  rw [symbols,neg_add,sub_eq_add_neg]

theorem pivot_exact (p : Transport.Path h M (ints E) (ints J) a₀ b₀ v w) :
    ∃ q : Plan.Match N J E,
      Recorded h E J a₀ b₀ q (Transport.endpoint h E - Transport.endpoint h J + v) ∧
      delta h (stationary p.models.1 p.models.2) q =
        symbols h (Transport.endpoint h E - Transport.endpoint h J + v) ∧
      ∀ t : Plan.Match N J E,
        delta h (stationary p.models.1 p.models.2) t =
          symbols h (Transport.endpoint h E - Transport.endpoint h J + v +
            (SG.plan N).value (variation t q)) := by
  obtain ⟨q,r,_⟩ := exact_pivot p
  refine ⟨q,r,?_,?_⟩
  · have z := r.intrinsic
    rw [p.sg] at z
    rw [prescribed_inverse p,z,add_comm]
  intro t
  rw [prescribed_inverse p,corrected p r]

end WilliamsSSE.Paper.Forward
end
