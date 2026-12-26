import Paper.PlaceSpan
import Mathlib.GroupTheory.PGroup

/-! # Generation in a finite abelian primary image -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central.Criteria
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat)
open Matrix Polynomial NumberField
variable {n m l k p d r : ℕ} {A : Mat n n} {M N : ZMat n}
variable {G : Type} [CommGroup G] [Fact p.Prime]

variable {H : Type} [CommGroup H] {u : Fin d → G}

omit [Fact p.Prime] in
theorem Complete.divisible (e : Complete p u) (f : G →* H) (t : ∀ i, f (u i) = 1)
    (m : ℕ) (x : G) : ∃ y, f x = f y ^ (p^m) := by
  induction m generalizing x with
  | zero => exact ⟨x,by simp⟩
  | succ m ih =>
    obtain ⟨z,y,a⟩ := e x
    obtain ⟨w,b⟩ := ih y
    exact ⟨w,by rw [a,map_mul,map_pow,b,pow_succ,pow_mul]; simp [combine,t]⟩

theorem Complete.generates (e : Complete p u) (f : G →* H)
    [Finite H] (h : IsPGroup p H) (x : G) :
    f x ∈ Subgroup.closure (Set.range (f ∘ u)) := by
  let L := Subgroup.closure (Set.range (f ∘ u))
  let g := (QuotientGroup.mk' L).comp f
  have t (i) : g (u i) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_closure (Set.mem_range_self i))
  obtain ⟨m,r⟩ := (h.to_quotient L).exists_card_eq
  obtain ⟨y,s⟩ := e.divisible g t m x
  apply (QuotientGroup.eq_one_iff (N:=L) (f x)).mp
  change g x = 1
  rw [s,← r,pow_card_eq_one']

end WilliamsSSE.Paper.Central.Criteria
end
