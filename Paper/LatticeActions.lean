import Paper.LatticeSystem

/-! # Transporting motion equations along an injection or a surjection -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module Matrix LinearMap
variable {M H T E : Type} [AddCommGroup M] [AddCommGroup H] [AddCommGroup T] [AddCommGroup E]
  {n m k N l : ℕ}
variable {a : System M k} {b : System H k} {c : System T k}
  {f : M →ₗ[ℤ] H} {g : H →ₗ[ℤ] T}

theorem power_along {A : End ℤ M} {B : End ℤ H}
    (h : ∀ x, f (A x)=B (f x)) (n : ℕ) (x : M) : f ((A^n) x)=(B^n) (f x) := by
  induction n with
  | zero => rw [pow_zero,pow_zero];rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,h,ih]

def System.from_injection (b : System H k) (f : M →ₗ[ℤ] H) (t : Function.Injective f)
    (A U V : End ℤ M) (p : ∀ x, f (A x)=b.A (f x))
    (q : ∀ x, f (U x)=b.U (f x)) (r : ∀ x, f (V x)=b.V (f x)) : System M k where
  A := A
  U := U
  V := V
  comm := LinearMap.ext fun x => t <| by
    rw [Module.End.mul_apply,Module.End.mul_apply,p,q,q,p]
    exact DFunLike.congr_fun b.comm _
  rev := LinearMap.ext fun x => t <| by
    rw [Module.End.mul_apply,Module.End.mul_apply,p,r,r,p]
    exact DFunLike.congr_fun b.rev _
  left := LinearMap.ext fun x => t <| by
    rw [Module.End.mul_apply,r,q,power_along p]
    exact DFunLike.congr_fun b.left _
  right := LinearMap.ext fun x => t <| by
    rw [Module.End.mul_apply,q,r,power_along p]
    exact DFunLike.congr_fun b.right _

def System.from_surjection (a : System M k) (f : M →ₗ[ℤ] H) (t : Function.Surjective f)
    (A U V : End ℤ H) (p : ∀ x, f (a.A x)=A (f x))
    (q : ∀ x, f (a.U x)=U (f x)) (r : ∀ x, f (a.V x)=V (f x)) : System H k where
  A := A
  U := U
  V := V
  comm := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := t y
    rw [Module.End.mul_apply,Module.End.mul_apply,← q,← p,← p,← q]
    exact congrArg f (DFunLike.congr_fun a.comm _)
  rev := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := t y
    rw [Module.End.mul_apply,Module.End.mul_apply,← r,← p,← p,← r]
    exact congrArg f (DFunLike.congr_fun a.rev _)
  left := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := t y
    rw [Module.End.mul_apply,← q,← r,← power_along p]
    exact congrArg f (DFunLike.congr_fun a.left _)
  right := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := t y
    rw [Module.End.mul_apply,← r,← q,← power_along p]
    exact congrArg f (DFunLike.congr_fun a.right _)

end WilliamsSSE.Paper.LatticeCharacter
end
