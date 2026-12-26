import Paper.LatticeInvariant

/-! # The pullback of the two equivariant surjections -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module Matrix LinearMap
variable {M H T E : Type} [AddCommGroup M] [AddCommGroup H] [AddCommGroup T] [AddCommGroup E]
  {n m k N l : ℕ}
variable {a : System M k} {b : System H k} {c : System T k}
  {f : M →ₗ[ℤ] H} {g : H →ₗ[ℤ] T}
variable {d : System E k} {w : E →ₗ[ℤ] E} {t : E →ₗ[ℤ] T}

def System.product (b : System H k) (d : System E k) : System (H × E) k where
  A := b.A.prodMap d.A
  U := b.U.prodMap d.U
  V := b.V.prodMap d.V
  comm := LinearMap.ext fun x =>
    Prod.ext (DFunLike.congr_fun b.comm x.1) (DFunLike.congr_fun d.comm x.2)
  rev := LinearMap.ext fun x =>
    Prod.ext (DFunLike.congr_fun b.rev x.1) (DFunLike.congr_fun d.rev x.2)
  left := by
    have l := power_along (f:=LinearMap.fst ℤ H E) (A:=b.A.prodMap d.A) (B:=b.A)
      (fun _ => rfl) k
    have r := power_along (f:=LinearMap.snd ℤ H E) (A:=b.A.prodMap d.A) (B:=d.A)
      (fun _ => rfl) k
    exact LinearMap.ext fun x =>
      Prod.ext ((DFunLike.congr_fun b.left x.1).trans (l x).symm)
        ((DFunLike.congr_fun d.left x.2).trans (r x).symm)
  right := by
    have l := power_along (f:=LinearMap.fst ℤ H E) (A:=b.A.prodMap d.A) (B:=b.A)
      (fun _ => rfl) k
    have r := power_along (f:=LinearMap.snd ℤ H E) (A:=b.A.prodMap d.A) (B:=d.A)
      (fun _ => rfl) k
    exact LinearMap.ext fun x =>
      Prod.ext ((DFunLike.congr_fun b.right x.1).trans (l x).symm)
        ((DFunLike.congr_fun d.right x.2).trans (r x).symm)

def square (g : H →ₗ[ℤ] T) (t : E →ₗ[ℤ] T) : Submodule ℤ (H × E) where
  carrier := {x | g x.1=t x.2}
  zero_mem' := (map_zero g).trans (map_zero t).symm
  add_mem' := fun {x y} a b =>
    (map_add g x.1 y.1).trans ((congrArg₂ (·+·) a b).trans (map_add t x.2 y.2).symm)
  smul_mem' := fun z x h =>
    (map_smul g z x.1).trans ((congrArg (z • ·) h).trans (map_smul t z x.2).symm)

theorem joined (u : Carries b c g) (v : Carries d c t) :
    Invariant (b.product d) (square g t) := by
  constructor
  · intro x h
    exact (u.time _).trans ((congrArg c.A h).trans (v.time _).symm)
  · intro x h
    exact (u.up _).trans ((congrArg c.U h).trans (v.up _).symm)
  intro x h
  exact (u.down _).trans ((congrArg c.V h).trans (v.down _).symm)

end WilliamsSSE.Paper.LatticeCharacter
end
