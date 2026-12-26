import Paper.LatticeTheta

/-! # Commuting lattice actions with a common delay for the inverse -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module Matrix LinearMap
variable {M H T E : Type} [AddCommGroup M] [AddCommGroup H] [AddCommGroup T] [AddCommGroup E]
  {n m k N l : ℕ}

structure System (M : Type) [AddCommGroup M] (k : ℕ) where
  A : Module.End ℤ M
  U : Module.End ℤ M
  V : Module.End ℤ M
  comm : A*U=U*A
  rev : A*V=V*A
  left : V*U=A^k
  right : U*V=A^k

variable {a : System M k} {b : System H k} {c : System T k}
  {f : M →ₗ[ℤ] H} {g : H →ₗ[ℤ] T}

structure Carries (a : System M k) (b : System H k) (f : M →ₗ[ℤ] H) : Prop where
  time : ∀ x, f (a.A x) = b.A (f x)
  up : ∀ x, f (a.U x) = b.U (f x)
  down : ∀ x, f (a.V x) = b.V (f x)

theorem Carries.refl (a : System M k) : Carries a a LinearMap.id :=
  ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

theorem Carries.trans (h : Carries a b f) (w : Carries b c g) : Carries a c (g.comp f) :=
  ⟨fun x => (congrArg g (h.time x)).trans (w.time _),
    fun x => (congrArg g (h.up x)).trans (w.up _),
    fun x => (congrArg g (h.down x)).trans (w.down _)⟩

def System.character [Module.Free ℤ M] [Module.Finite ℤ M] (a : System M k) (N : ℕ) :=
  theta N a.A a.U

theorem Carries.iso [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ H] [Module.Finite ℤ H]
    (h : Carries a b f) (e : Function.Bijective f) (N : ℕ) : b.character N=a.character N :=
  theta_equiv N b.comm b.left (LinearEquiv.ofBijective f e) h.time h.up

end WilliamsSSE.Paper.LatticeCharacter
end
