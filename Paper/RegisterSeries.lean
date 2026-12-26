import Paper.RegisterCoords

/-! # Polynomially many summands in a rational vector space -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Module
variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℚ (V x)]
  {o : ∀ x, Basis (Fin (n x)) ℚ (V x)} {z w : ∀ x, V x}
  {Λ : ∀ x, AddSubgroup (V x)}

theorem Coordinates.combine {m : X → ℕ} {b : ∀ x, Fin (m x) → V x} {a : ∀ x, Fin (m x) → ℚ}
    (p : Short Γ m) (q : ∀ {Y : Type} (v : Y → X) (i : ∀ y, Fin (m (v y))),
      Ratio (Γ.after v) (fun y => a (v y) (i y)))
    (h : ∀ {Y : Type} (v : Y → X) (i : ∀ y, Fin (m (v y))),
      Coordinates (Γ.after v) (fun y => o (v y)) (fun y => b (v y) (i y))) :
    Coordinates Γ o (fun x => ∑ i, a x i • b x i) := by
  intro Y v j
  simp only [map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
  apply Ratio.sumFin (p.after v)
  intro Z u i
  exact (q (v ∘ u) i).mul (h (v ∘ u) i id (fun z => j (u z)))

theorem Coordinates.change {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℚ (W x)]
    {m : X → ℕ} {b : ∀ x, Basis (Fin (m x)) ℚ (W x)}
    (p : Short Γ n) (q : Coordinates Γ o z) (f : ∀ x, V x →+ W x)
    (h : ∀ {Y : Type} (v : Y → X) (i : ∀ y, Fin (n (v y))),
      Coordinates (Γ.after v) (fun y => b (v y)) (fun y => f (v y) (o (v y) (i y)))) :
    Coordinates Γ b (fun x => f x (z x)) := by
  refine (Coordinates.combine (a:=fun x i => (o x).repr (z x) i)
    (b:=fun x i => f x (o x i)) p (fun v i => q v i) h).congr ?_
  intro x
  simpa only [map_sum,map_rat_smul] using congrArg (f x) ((o x).sum_repr (z x))

end WilliamsSSE.Paper.Machine
end
