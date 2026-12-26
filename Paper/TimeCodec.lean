import Paper.TimeRaw

/-! # Unambiguous signed input records -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Williams.PositiveDelay
open Machine.Binary
open ShortLag (digits)
variable {A : X → WilliamsSSE.Square} {t : X → ℕ}
open Finset
variable {k l : ℕ}

theorem number_injective : Function.Injective number := by
  intro i j h
  have e := congrArg Nat.unpair h
  simp only [number,Nat.unpair_pair,Prod.mk.injEq] at e
  omega

theorem vector_injective : Function.Injective (vector (k:=k)) := by
  intro u w h
  funext i
  apply number_injective
  have q := congrArg (fun z => head (drop z i.val)) h
  exact (head_encode (fun j => number (u j)) 0 i).symm.trans
    (q.trans (head_encode (fun j => number (w j)) 0 i))

theorem buffer_injective :
    Function.Injective (buffer (a:=k) (b:=l)) := by
  intro M N h
  ext i j
  have q := congrArg (fun z => head (drop z i.val)) h
  have w := (head_encode (fun i => vector (M i)) 0 i).symm.trans
    (q.trans (head_encode (fun i => vector (N i)) 0 i))
  exact congrFun (vector_injective w) j

theorem orbit_injective : Function.Injective orbitCode := by
  rintro ⟨A,u⟩ ⟨B,w⟩ h
  obtain ⟨e,g⟩ := write_injective (vector u+1) (vector w+1) h
  change A=B at e
  subst B
  have := vector_injective (Nat.add_right_cancel g)
  subst w
  rfl

end WilliamsSSE.Paper.Fast
end
