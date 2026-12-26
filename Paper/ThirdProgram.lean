import Paper.LowNine

/-! # Arithmetic programs for the period-three computation -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LowPeriods.Arithmetic
open Williams.PositiveDelay Williams.StationaryTriangles WilliamsSSE.Signed
open Matrix Finset
variable {X I : Type} {Γ Δ Φ U V : Set (X → ℤ)} {a b c m n d : ℕ}
  {f g : X → ℤ}

/-- Available operations on integer wires. The two divisions have fixed denominators. -/
inductive Op
  | add | sub | mul | half | third

def Op.eval : Op → ℤ → ℤ → ℤ
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y
  | .half, x, _ => x / 2
  | .third, x, _ => x / 3

/-- Each wire is a function of the *whole* input. A step chooses one operation and
two existing wires before the input is given, and keeps the result for later use. -/
inductive Run (Γ : Set (X → ℤ)) : ℕ → Set (X → ℤ) → Prop
  | empty : Run Γ 0 Γ
  | next {k : ℕ} {Δ : Set (X → ℤ)} {f g : X → ℤ}
      (t : Run Γ k Δ) (u : f ∈ Δ) (v : g ∈ Δ) (o : Op) :
      Run Γ (k+1) (insert (fun x => o.eval (f x) (g x)) Δ)

theorem Run.keeps (h : Run Γ a Δ) : Γ ⊆ Δ := by
  induction h with
  | empty => exact Set.Subset.rfl
  | next _ _ _ _ ih => exact ih.trans (Set.subset_insert _ _)

theorem Run.resume (h : Run Γ a Δ) (t : Run Φ b U) (p : Φ ⊆ Δ) :
    ∃ V, Run Γ (a+b) V ∧ Δ ⊆ V ∧ U ⊆ V := by
  induction t with
  | empty => exact ⟨Δ,h,Set.Subset.rfl,p⟩
  | next _ x y o ih =>
    obtain ⟨V,s,i,e⟩ := ih
    exact ⟨_,s.next (e x) (e y) o,i.trans (Set.subset_insert _ _),Set.insert_subset_insert e⟩

def Cost (Γ : Set (X → ℤ)) (a : ℕ) (U : Set (X → ℤ)) : Prop :=
  ∃ k Δ, k ≤ a ∧ Run Γ k Δ ∧ U ⊆ Δ

abbrev Term (Γ : Set (X → ℤ)) (a : ℕ) (f : X → ℤ) := Cost Γ a {f}

end WilliamsSSE.Paper.LowPeriods.Arithmetic
end
