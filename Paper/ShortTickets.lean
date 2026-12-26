import Paper.ShortRows

/-!
# The packing that sends each name to its specified row
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ShortEdges
open Williams Williams.Components WilliamsSSE.Bridge WilliamsSSE.Signed WilliamsSSE.Paper
open Matrix Polynomial Periods Decoration
open scoped Fin.CommRing Fin.NatCast
variable {m n l d : ℕ} {A : Mat m m} {B : Mat n n} {g : Fin m → Fin n}
variable {R : Mat m n} {live : Fin m → Prop} {name : Fin m → Fin n → ℕ → ℕ}

namespace Rows

def read (t : Rows g live R B name) (i j : Fin n)
    (u : Parts (gate g live) R i j) : Fin (B i j) :=
  ⟨name u.1 j u.2.2,by
    obtain ⟨k,f,_⟩ := gate_eq.mp u.2.1.isLt
    have bound := t.land u.1 j u.2.2 k u.2.2.isLt
    rwa [f] at bound⟩

theorem unique (t : Rows g live R B name) (i j : Fin n) :
    Function.Injective (t.read i j) := by
  rintro ⟨u,p,a⟩ ⟨v,q,b⟩ h
  obtain ⟨s,e,z⟩ := gate_eq.mp p.isLt
  obtain ⟨r,f,w⟩ := gate_eq.mp q.isLt
  obtain ⟨rfl,k⟩ := t.once u v j a b s r a.isLt b.isLt (e.trans f.symm)
    (congrArg Fin.val h)
  have x : p = q := Fin.ext (z.trans w.symm)
  rw [x,show a=b from Fin.ext k]

theorem full (t : Rows g live R B name) (i j : Fin n) :
    Function.Surjective (t.read i j) := by
  intro a
  obtain ⟨u,b,k,f,r,w⟩ := t.reach i j a a.isLt
  exact ⟨⟨u,⟨0,gate_eq.mpr ⟨k,f,rfl⟩⟩,⟨b,r⟩⟩,Fin.ext w⟩

def pack (t : Rows g live R B name) : Packing B (gate g live) R :=
  fun i j => (Equiv.ofBijective _ ⟨t.unique i j,t.full i j⟩).symm

theorem key (t : Rows g live R B name) (i j : Fin n) (a : Fin (B i j)) :
    name (t.pack i j a).1 j (t.pack i j a).2.2 = a.val :=
  congrArg Fin.val ((t.pack i j).symm_apply_apply a)

end Rows

end WilliamsSSE.Paper.ShortEdges
end
