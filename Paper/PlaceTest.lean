import Paper.PlaceCharacter

/-! # A residue-minor certificate on the entire integral centralizer -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central.Criteria
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat)
open Matrix Polynomial NumberField
variable {n m l k p d r : ℕ} {A : Mat n n} {M N : ZMat n}
variable [ir : Fact (Irreducible (poly A))] [NeZero n]

structure Sample (A : Mat n n) (p : ℕ) where
  prime : ℕ
  valid : Nat.Prime prime
  divides : p ∣ prime-1
  root : ZMod prime
  simple : letI : Fact (Nat.Prime prime) := ⟨valid⟩
           Simple A root

variable [Fact p.Prime]

def Sample.test (z : Sample A p) : Check (group A false) p :=
  letI : Fact (z.prime.Prime) := ⟨z.valid⟩
  rootTest z.divides z.simple

theorem signed_and_ordered (h : PrimitiveGraph A) (a : IsUnit (ints A))
    (v : Fin d → Sample A p) (u : Fin d → group A false)
    (w : rankLimit A p ≤ d) (e : (minor (fun i => (v i).test) u).det ≠ 0) :
    Complete p u ∧
      ∀ {H : Type} [CommGroup H] [Finite H], IsPGroup p H → ∀ f : group A true →* H,
        f.range = Subgroup.closure (Set.range (f ∘ adjust h a ∘ u)) :=
  ⟨complete h a w e,fun hp f => criterion h a w e hp f⟩

end WilliamsSSE.Paper.Central.Criteria
end
