import Paper.LabelWrite
import Paper.TimeAccess

/-! # Reading the m − 1 symbol coordinates without the trivial slot -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast.Materialize
open Williams WilliamsSSE.Bridge Polynomial
open WilliamsSSE.Paper.Factorial
variable {U V : Type} {Γ : View U} {Δ : View V}
variable {n d b a i : U → ℕ} {F G : U → Z}
open Williams.Layer Symbols
open scoped Fin.CommRing
variable {N : ℕ} {v : ∀ x, SG.Vector (n x)}
open Machine.Binary
open ShortLag (digits)

abbrev Request := (m : ℕ) × SG.Vector m

def position {m : ℕ} (i : Fin (m-1)) : Fin m :=
  ⟨i.val+1,by omega⟩

def residues (z : Request) (i : Fin (z.1-1)) := ((-z.2) (position i)).val

def input (z : Request) := push z.1 (encode (residues z) 1)

theorem letters (z : Request) (i : Fin (z.1-1)) :
    residues z i < i.val+2 := ((-z.2) (position i)).isLt

theorem zero_slot (z : Request) (i : Fin z.1) (h : i.val = 0) :
    ((-z.2) i).val = 0 := by
  have := ((-z.2) i).isLt
  omega

theorem later (z : Request) (i : Fin z.1) (h : i.val ≠ 0) :
    residues z ⟨i.val-1,by omega⟩ = ((-z.2) i).val := by
  have e : position (m:=z.1) ⟨i.val-1,by omega⟩ = i := Fin.ext (by dsimp [position];omega)
  rw [residues,e]

theorem input_injective : Function.Injective input := by
  rintro ⟨m,u⟩ ⟨n,w⟩ e
  have h : m=n := by simpa only [input,head_push] using congrArg head e
  subst n
  have d := congrArg tail e
  simp only [input,tail_push] at d
  have a : -u = -w := by
    funext i
    apply Fin.ext
    by_cases q : i.val = 0
    · exact (zero_slot ⟨m,u⟩ i q).trans (zero_slot ⟨m,w⟩ i q).symm
    let j : Fin (m-1) := ⟨i.val-1,by omega⟩
    have y := congrArg (fun x => head (drop x j.val)) d
    simp only [head_encode] at y
    exact (later ⟨m,u⟩ i q).symm.trans (y.trans (later ⟨m,w⟩ i q))
  rw [neg_inj.mp a]

end WilliamsSSE.Paper.Fast.Materialize
end
