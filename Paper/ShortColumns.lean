import Paper.ShortRows

/-!
# Recovering local edge numbers after duplicating columns
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ShortEdges
open Williams Williams.Components WilliamsSSE.Bridge WilliamsSSE.Signed WilliamsSSE.Paper
open Matrix Polynomial Periods Decoration
open scoped Fin.CommRing Fin.NatCast
variable {m n l d : ℕ} {A : Mat m m} {B : Mat n n} {g : Fin m → Fin n}
variable {R : Mat m n} {live : Fin m → Prop} {name : Fin m → Fin n → ℕ → ℕ}

/-- Inactive columns are zero. All other columns are pulled back without a permutation. -/
def Copies (g : Fin m → Fin n) (live : Fin m → Prop) (A : Mat m m) (R : Mat m n) :=
  ∀ i j a, a < A i j ↔ live j ∧ a < R i (g j)

namespace Copies

def localNo (s : Copies g live A R) (i j : Fin m)
    (u : Parts R (gate g live) i j) : Fin (A i j) :=
  ⟨u.2.1.val,by
    obtain ⟨k,f,_⟩ := gate_eq.mp u.2.2.isLt
    exact (s i j _).mpr ⟨k,by rw [f]; exact u.2.1.isLt⟩⟩

theorem unique (s : Copies g live A R) (i j : Fin m) :
    Function.Injective (s.localNo i j) := by
  rintro ⟨u,a,p⟩ ⟨v,b,q⟩ h
  obtain ⟨_,e,z⟩ := gate_eq.mp p.isLt
  obtain ⟨_,f,w⟩ := gate_eq.mp q.isLt
  obtain rfl := e.symm.trans f
  have x : p = q := Fin.ext (z.trans w.symm)
  have v := congrArg Fin.val h
  rw [x,show a=b from Fin.ext v]

theorem full (s : Copies g live A R) (i j : Fin m) :
    Function.Surjective (s.localNo i j) := by
  intro a
  obtain ⟨k,r⟩ := (s i j _).mp a.isLt
  exact ⟨⟨g j,⟨a.val,r⟩,⟨0,gate_eq.mpr ⟨k,rfl,rfl⟩⟩⟩,rfl⟩

def pack (s : Copies g live A R) : Packing A R (gate g live) :=
  fun i j => (Equiv.ofBijective _ ⟨s.unique i j,s.full i j⟩).symm

theorem key (s : Copies g live A R) (i j : Fin m) (a : Fin (A i j)) :
    (s.pack i j a).2.1.val = a.val :=
  congrArg Fin.val ((s.pack i j).symm_apply_apply a)

end Copies

end WilliamsSSE.Paper.ShortEdges
end
