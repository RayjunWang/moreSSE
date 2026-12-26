import Paper.CentralRank

/-! # A finite independence test for extra parity characters -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat)
open Second Matrix Finset
open scoped Fin.CommRing Fin.NatCast
variable {n d m p k l : ℕ} {b : Bool} {A : Mat n n}
  {X Y : Matrix (Fin n) (Fin n) ℤ} {R : Type} [CommRing R]
variable {G L T : Type} [Group G] [AddCommGroup L] [AddCommGroup T]
  {f : G →* Multiplicative L} {χ : G →* Multiplicative T}

abbrev Test (G : Type) [Group G] := G →* Multiplicative Bit

def bits (u : Test G) (v : Fin d → Test G) : Fin (d+1) → Test G := Fin.cons u v

def assemble (u : Test G) (v : Fin d → Test G) :
    G →* Multiplicative (Fin (d+1) → Bit) where
  toFun x := Multiplicative.ofAdd (fun i => (bits u v i x).toAdd)
  map_one' := by
    apply Multiplicative.toAdd.injective
    funext i
    change (bits u v i 1).toAdd=0
    rw [map_one];rfl
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    funext i
    change (bits u v i (x*y)).toAdd=(bits u v i x).toAdd+(bits u v i y).toAdd
    rw [map_mul];rfl

theorem first (u : Test G) (v : Fin d → Test G) (x : G) :
    (assemble u v x).toAdd 0=(u x).toAdd := rfl

theorem later (u : Test G) (v : Fin d → Test G) (x : G) (i : Fin d) :
    (assemble u v x).toAdd i.succ=(v i x).toAdd := by
  change (bits u v i.succ x).toAdd=_
  rw [bits,Fin.cons_succ]

theorem kernel (u : Test G) (v : Fin d → Test G)
    (e : ∀ x ∈ f.ker, u x=1 ∧ ∀ i, v i x=1) :
    f.ker ≤ (assemble u v).ker := by
  intro x y
  apply Multiplicative.toAdd.injective
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [first,(e x y).1];rfl
  rw [later,(e x y).2];rfl

theorem detect [Module.Finite ℤ L] [Module.Free ℤ L]
    (u : Test G) (v : Fin d → Test G)
    (bound : Module.finrank ℤ L ≤ d)
    (e : ∀ x ∈ f.ker, u x=1 ∧ ∀ i, v i x=1)
    (basis : ∀ z : Fin d → Bit, ∃ x, u x=1 ∧ ∀ i, (v i x).toAdd=z i)
    (x : G) : u x=1 := by
  by_contra h
  have a : (u x).toAdd=1 := by
    have q : (u x).toAdd ≠ 0 := fun t => h (Multiplicative.toAdd.injective t)
    exact (show ∀ t : Bit, t ≠ 0 → t=1 by decide) _ q
  apply fewer bound (kernel u v e)
  intro y
  obtain ⟨p,r⟩ : ∃ p, (u p).toAdd=y.toAdd 0 := by
    by_cases b : y.toAdd 0=0
    · exact ⟨1,by rw [map_one,b];rfl⟩
    exact ⟨x,a.trans ((show ∀ t : Bit, t ≠ 0 → t=1 by decide) _ b).symm⟩
  obtain ⟨q,s,t⟩ := basis (fun i => y.toAdd i.succ-(v i p).toAdd)
  refine ⟨q*p,Multiplicative.toAdd.injective ?_⟩
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [first,map_mul,s,one_mul,r]
  rw [later,map_mul,addTwo,t,sub_add_cancel]

end WilliamsSSE.Paper.Central
end
