import Paper.LocalIntersection

/-! # Pulling an arbitrary specified rational isomorphism into a single space -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Local
open Matrix Module WilliamsSSE.Lattice Forms
variable {ι : Type} {n K N H d δ k : ℕ}
  {X Y Z : Tuple ι n} {w : ι → ℤ} {A B : Forms.Square n}
variable {V : Type} [AddCommGroup V] [Module ℚ V]
  {L M J : AddSubgroup V} {T : ι → Endo V} {S : Endo V}
  {C R : ℚ} {a : Gauge V} {b c e : Basis (Fin n) ℚ V}
variable {P Q U W : Mat n}

def lattice (b : Basis (Fin n) ℚ V) : AddSubgroup V where
  carrier := {v | ∀ i, ∃ z : ℤ, b.repr v i=z}
  zero_mem' := fun _ => ⟨0,by simp⟩
  add_mem' := by
    intro x y h g i
    obtain ⟨z,a⟩ := h i
    obtain ⟨u,c⟩ := g i
    exact ⟨z+u,by simp [a,c]⟩
  neg_mem' := by
    intro x h i
    obtain ⟨z,e⟩ := h i
    exact ⟨-z,by simp [e]⟩

theorem integral (b : Basis (Fin n) ℚ V) : Integral (lattice b) b := by
  refine ⟨fun i j => ?_,fun _ h => h⟩
  exact ⟨if i=j then 1 else 0,by by_cases e : i=j <;> simp [e]⟩

def Represents (T : ι → Endo V) (b : Basis (Fin n) ℚ V) (X : Tuple ι n) :=
  ∀ i, rational n (X i) = coords b b (T i)

theorem realization (u : Stable T L) (x : Integral L b) : Represents T b (tuple T b) :=
  fun i => on_grid x x (u i)

theorem Represents.stable (h : Represents T b X) : Stable T (lattice b) :=
  fun i => (into_iff (integral b) (integral b)).mp ⟨X i,h i⟩

theorem Represents.eq (h : Represents T b X) : tuple T b = X :=
  funext fun i => faithful _ ((realization h.stable (integral b) i).trans (h i).symm)

theorem bases (b : Basis (Fin n) ℚ V) (l : P*Q=1) (r : Q*P=1) :
    ∃ c : Basis (Fin n) ℚ V, swap b c=P ∧ swap c b=Q := by
  let c := b.map (Matrix.toLinOfInv b b l r)
  have a : swap b c=P := by
    ext i j
    rw [swap,entries]
    change b.repr (toLin b b P (b j)) i = _
    rw [← LinearMap.toMatrix_apply,LinearMap.toMatrix_toLin]
  refine ⟨c,a,?_⟩
  calc
    swap c b = swap c b*(P*Q) := by rw [l,mul_one]
    _ = Q := by rw [← mul_assoc,← a,swap_swap,swap_self,one_mul]

theorem pull (h : Represents T b X) (p : Arrow X Y P Q) :
    ∃ c : Basis (Fin n) ℚ V, Represents T c Y ∧ swap b c=P ∧ swap c b=Q := by
  obtain ⟨c,l,r⟩ := bases b p.left p.right
  refine ⟨c,fun i => ?_,l,r⟩
  calc
    _ = Q * (P * rational n (Y i)) := by rw [← mul_assoc,p.right,one_mul]
    _ = _ := by
      rw [← p.law,h i,← l,← r,swap,swap,coords_mul,coords_mul,mul_one,one_mul]

end WilliamsSSE.Paper.Local
end
