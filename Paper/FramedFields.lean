import Paper.Wire

/-!
# Exact parsing of individual binary messages
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Protocol.Wire.Framed
open Binding Codec Game
open scoped Classical

abbrev Bits := List (ZMod 2)
variable {n : ℕ} {A : Type}

def write (code : A ≃ Vec n) (x : A) : Bits := List.ofFn (code x)

def parse (code : A ≃ Vec n) (s : Bits) : Option A :=
  if s.length = n then some (code.symm (fun i => s.getD i.val 0)) else none

theorem width (code : A ≃ Vec n) (x : A) : (write code x).length = n :=
  List.length_ofFn

theorem malformed (code : A ≃ Vec n) (s : Bits) :
    parse code s = none ↔ s.length ≠ n := by
  unfold parse
  split <;> simp_all

theorem round_trip (code : A ≃ Vec n) (x : A) : parse code (write code x) = some x := by
  rw [parse,if_pos (width ..)]
  have h : (fun i : Fin n => (write code x).getD i.val 0) = code x := by
    funext i
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by rw [width];exact i.isLt)]
    simp [write]
  rw [h,Equiv.symm_apply_apply]

theorem parsed (code : A ≃ Vec n) (s : Bits) (x : A) :
    parse code s = some x ↔ s = write code x := by
  refine ⟨fun w => ?_,by rintro rfl;exact round_trip _ _⟩
  unfold parse at w
  split at w
  next h =>
    obtain rfl := Option.some.inj w
    rw [write,Equiv.apply_symm_apply]
    apply List.ext_getElem
    · simpa using h
    intro i a b
    rw [List.getElem_ofFn]
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem a]
    rfl
  contradiction

end SSEID.Protocol.Wire.Framed
end
