import Paper.StableBasis

/-! # Clearing the common denominator on the enlarged order -/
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

theorem clear_all (p : Projection t P n) (m : up Y=d • P.val)
    {x : algebra A l} (h : x ∈ adjoin (embed A l).range p) :
    ∃ X, up X=(d:ℚ) • x.val := by
  obtain ⟨_,⟨X,rfl⟩,_,⟨V,rfl⟩,rfl⟩ := h
  refine ⟨d • X.val+Y*V.val,?_⟩
  change up _=(d:ℚ) • (up X.val+P.val*up V.val)
  rw [map_add,map_nsmul,map_mul,m,smul_mul_assoc,smul_add,Nat.cast_smul_eq_nsmul,
    Nat.cast_smul_eq_nsmul]

theorem measure (p : Projection t P n) (m : up Y=d • P.val)
    (hd : 0<d) (h : Peak a entry) :
    ∃ g : Gauge (algebra A l), discrete (adjoin (embed A l).range p).toAddSubgroup g ∧
      ∀ x, g x=(d:ℚ)*a x.val := by
  let S : (algebra A l) →ₗ[ℚ] Matrix J J ℚ := (d:ℚ) • (algebra A l).toSubmodule.subtype
  let f := fun i => (entry i).comp S
  have k : (d:ℚ) ≠ 0 := by positivity
  have u (x : algebra A l) (y : ∀ i, f i x=0) : x=0 := by
    have z : (d:ℚ) • x.val=0 := Matrix.ext fun i j => y (i,j)
    exact Subtype.ext ((smul_eq_zero.mp z).resolve_left k)
  obtain ⟨g,j⟩ := peak (f:=f) u
  refine ⟨g,j.regular (L:=(adjoin (embed A l).range p).toAddSubgroup) ?_,fun x => ?_⟩
  · intro x hx i
    obtain ⟨X,v⟩ := clear_all p m hx
    refine ⟨X i.1 i.2,?_⟩
    change entry i ((d:ℚ) • x.val)=_
    rw [← v];rfl
  have w : g x=a ((d:ℚ) • x.val) := le_antisymm
    (j.le (a.nonneg _) (fun i => h.bound ((d:ℚ) • x.val) i)) (h.le (g.nonneg _) (fun i => j.bound x i))
  rw [w,a.scale,abs_of_nonneg (Nat.cast_nonneg d)]

end WilliamsSSE.Paper.StableOrder
end
