import Paper.XiPair
import Paper.PrimaryIsomorphism
import Mathlib.Algebra.Module.LinearMap.Rat

/-! # Rational forms of the integral time, motion and complement -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module LinearMap Polynomial
variable {M H T K : Type} [AddCommGroup M] [Module ℚ M]
  [AddCommGroup H] [Module ℚ H] [AddCommGroup T] [Module ℚ T]
  {n k N : ℕ} {s : System M k} {b : System H k} {c : System T k}
  {f : M →ₗ[ℚ] H} {g : H →ₗ[ℚ] T} {S : Submodule ℚ M} {v : SG.Vector N}

def rational (A : End ℤ M) : End ℚ M := A.toAddMonoidHom.toRatLinearMap

theorem rational_mul (A B : End ℤ M) : rational (A*B)=rational A*rational B := rfl

theorem rational_pow (A : End ℤ M) (n : ℕ) : rational (A^n)=rational A^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero];rfl
  | succ n ih => rw [pow_succ,pow_succ,rational_mul,ih]

def System.time (s : System M k) := rational s.A
def System.up (s : System M k) := rational s.U
def System.down (s : System M k) := rational s.V

theorem System.commute_up (s : System M k) : Commute s.time s.up := congrArg rational s.comm
theorem System.commute_down (s : System M k) : Commute s.time s.down := congrArg rational s.rev

theorem System.rscale (s : System M k) (i : ℕ) :
    (s.scale i).up=s.time^i*s.up := by
  change rational (s.A^i*s.U)=rational s.A^i*rational s.U
  rw [rational_mul,rational_pow]

structure Stable (s : System M k) (S : Submodule ℚ M) : Prop where
  time : ∀ ⦃x⦄, x ∈ S → s.A x ∈ S
  up : ∀ ⦃x⦄, x ∈ S → s.U x ∈ S
  down : ∀ ⦃x⦄, x ∈ S → s.V x ∈ S

def Atom (s : System M k) :=
  ∀ S : Submodule ℚ M, Stable s S → S=⊥ ∨ S=⊤

def Stable.first (w : Stable s S) : System S k :=
  s.from_injection (S.subtype.restrictScalars ℤ) Subtype.val_injective
    ((s.time.restrict w.time).restrictScalars ℤ)
    ((s.up.restrict w.up).restrictScalars ℤ) ((s.down.restrict w.down).restrictScalars ℤ)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

def Stable.last (w : Stable s S) : System (M ⧸ S) k :=
  s.from_surjection (S.mkQ.restrictScalars ℤ) S.mkQ_surjective
    ((S.mapQ S s.time w.time).restrictScalars ℤ)
    ((S.mapQ S s.up w.up).restrictScalars ℤ) ((S.mapQ S s.down w.down).restrictScalars ℤ)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem Stable.incl (w : Stable s S) : Carries w.first s (S.subtype.restrictScalars ℤ) :=
  ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

theorem Stable.out (w : Stable s S) : Carries s w.last (S.mkQ.restrictScalars ℤ) :=
  ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

theorem sub_exact (S : Submodule ℚ M) : Primary.Exact S.subtype S.mkQ := by
  refine ⟨Subtype.val_injective,S.mkQ_surjective,?_⟩
  intro y
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact ⟨fun h => ⟨⟨y,h⟩,rfl⟩,by rintro ⟨x,rfl⟩;exact x.property⟩

theorem forget_exact (e : Primary.Exact f g) : Sequence (f.restrictScalars ℤ) (g.restrictScalars ℤ) :=
  ⟨e.inj,e.onto,e.mid⟩

end WilliamsSSE.Paper.LatticeCharacter
end
