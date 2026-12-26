import Paper.ThirdSuffix

/-! # The two input rectangles and the shared table of suffix sums -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LowPeriods.Arithmetic
open Williams.PositiveDelay Williams.StationaryTriangles WilliamsSSE.Signed
open Matrix Finset
open scoped Fin.CommRing Fin.NatCast
variable {m n : ℕ}

abbrev Pair (m n : ℕ) := Rect m n × Rect n m

/-- Free wires are constants and entries of the two input rectangles. -/
def inputs (m n : ℕ) : Set (Pair m n → ℤ) :=
  {w | (∃ z, w = fun _ => z) ∨ (∃ i k, w = fun x => x.1 i k) ∨
                               (∃ k i, w = fun x => x.2 k i)}

def entry (i j : Fin m) (k : Fin n) (x : Pair m n) := face x.1 x.2 i j k

def table (m n : ℕ) := ⋃ i : Fin m, ⋃ j : Fin m, tails (entry (n:=n) i j) 0

def ready (m n : ℕ) := inputs m n ∪ table m n

theorem basic (m n : ℕ) : Constants (inputs m n) := fun z => Or.inl ⟨z,rfl⟩

theorem constants (m n : ℕ) : Constants (ready m n) := fun z => Or.inl (basic m n z)

theorem left {Γ : Set (Pair m n → ℤ)} (e : inputs m n ⊆ Γ) (i : Fin m) (k : Fin n) :
    Term Γ 0 (fun x => x.1 i k) := wire (e (Or.inr (Or.inl ⟨i,k,rfl⟩)))

theorem right {Γ : Set (Pair m n → ℤ)} (e : inputs m n ⊆ Γ) (k : Fin n) (i : Fin m) :
    Term Γ 0 (fun x => x.2 k i) := wire (e (Or.inr (Or.inr ⟨k,i,rfl⟩)))

theorem face_cost {Γ : Set (Pair m n → ℤ)} (e : inputs m n ⊆ Γ) (i j : Fin m) (k : Fin n) :
    Term Γ 1 (fun x => face x.1 x.2 i j k) := (left e i k).mul (right e k j)

theorem input_mem (m n : ℕ) : inputs m n ⊆ ready m n := Set.subset_union_left

theorem table_cost (m n : ℕ) : Cost (inputs m n) (m*(m*(n*(1+1)))) (table m n) := by
  apply outputs
  intro i
  apply outputs
  intro j
  exact all_tails (basic m n) (face_cost Set.Subset.rfl i j) 0 (Nat.zero_le n)

end WilliamsSSE.Paper.LowPeriods.Arithmetic
end
