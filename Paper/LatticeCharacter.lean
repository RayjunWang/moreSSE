import Paper.LatticeProjection
import Paper.LatticeUnipotent

/-! # The stationary character on a rational time space -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module Matrix LinearMap
variable {M H T E : Type} [AddCommGroup M] [AddCommGroup H] [AddCommGroup T] [AddCommGroup E]
  {n m k N l : ℕ}
variable {a : System M k} {b : System H k} {c : System T k}
  {f : M →ₗ[ℤ] H} {g : H →ₗ[ℤ] T}
variable {v w x y : SG.Vector N}
variable {S : Submodule ℤ M} {A U : End ℤ M}

variable {D : Submodule ℤ H} [Module.IsTorsionFree ℤ M] [Module.IsTorsionFree ℤ H]
  [Module.IsTorsionFree ℤ T]

namespace Admits

def character (p : Admits a S) (N : ℕ) := (p.delayed N).choose

theorem realizes (p : Admits a S) (N : ℕ) : Delayed a N (p.character N) := (p.delayed N).choose_spec

theorem independent (hn : 0 < N) {R : Submodule ℤ M} (p : Admits a S) (q : Admits a R) :
    p.character N=q.character N :=
  Delayed.unique hn (p.realizes N) (q.realizes N)

theorem on_exact (hn : 0 < N) (s : Sequence f g) (u : Carries a b f)
    (v : Carries b c g) (p : Admits b D) :
    p.character N = (p.preimage u s.inj).character N + (p.image v s.onto).character N := by
  obtain ⟨x,y,h,w,t⟩ := (p.realizes N).split hn s u v
  rw [t,Delayed.unique hn h ((p.preimage u s.inj).realizes N),
    Delayed.unique hn w ((p.image v s.onto).realizes N)]

theorem unipotent (hn : 0 < N) (p : Admits a S) (h : IsNilpotent (a.U-1)) : p.character N=0 :=
  (p.realizes N).unipotent hn h

theorem in_basis (hn : 0 < N) [Module.Finite ℤ S] [Module.Free ℤ S] (p : Admits a S)
    (q : Invariant (a.scale n) S) (o : Basis (Fin m) ℤ S) :
    p.character N =
      read N o q.rest.A q.rest.U - n • read N o q.rest.A q.rest.A := by
  have e := Delayed.unique hn (p.realizes N) (Delayed.of_lattice q.into Subtype.val_injective p.full N)
  rw [e,System.character,System.character,theta_basis N o q.rest.comm q.rest.left,
    theta_basis N o q.rest.tick.comm q.rest.tick.left]
  rfl

end Admits

end WilliamsSSE.Paper.LatticeCharacter
end
