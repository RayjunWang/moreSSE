import Paper.LabelDecode

/-! # The algorithm on the entire Cartesian product of canonical residues -/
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

/-- Each residue is given in the symbol basis of the manuscript. -/
structure Label where
  m : ℕ
  large : 2 ≤ m
  digit : Fin (m-1) → ℕ
  bounded : ∀ i, digit i < i.val+2

namespace Label

def symbol (z : Label) : SG.Vector z.m := fun i =>
  if h : i.val = 0 then 0 else
    let j : Fin (z.m-1) := ⟨i.val-1,by omega⟩
    ⟨z.digit j, (z.bounded j).trans_le (by dsimp [j];omega)⟩

def query (z : Label) : Request := ⟨z.m,-z.symbol⟩
def matrix (z : Label) : Square := representative (-z.symbol)
def code (z : Label) := push z.m (encode z.digit 1)

theorem read (z : Label) : residues z.query = z.digit := by
  funext i
  change Fin (z.m-1) at i
  change ((- -z.symbol) (position (m:=z.m) i)).val = _
  have t : (position (m:=z.m) i).val ≠ 0 := Nat.succ_ne_zero i.val
  rw [neg_neg,symbol,dif_neg t]
  rfl

theorem code_eq (z : Label) : input z.query = z.code := by
  rw [input,z.read]
  rfl

theorem time : Polytime Label.m code (fun z => write z.matrix 1) := by
  obtain ⟨R,t,k,M,P,h⟩ := level_time
  refine ⟨R,t,k,M,P,fun z => ?_⟩
  rw [← z.code_eq]
  exact h z.query

def fromVector {m : ℕ} (h : 2 ≤ m) (a : SG.Vector m) : Label :=
  ⟨m,h,residues ⟨m,a⟩,letters ⟨m,a⟩⟩

theorem recovered {m : ℕ} (h : 2 ≤ m) (a : SG.Vector m) :
    (fromVector h a).query = ⟨m,a⟩ := by
  apply input_injective
  rw [code_eq]
  rfl

theorem from_matrix {m : ℕ} (h : 2 ≤ m) (a : SG.Vector m) :
    (fromVector h a).matrix = representative a :=
  congrArg (fun z : Request => representative z.2) (recovered h a)

theorem complete {m : ℕ} (h : 2 ≤ m) (Y : Square) (e : ShiftEquivalent (source m) Y) :
    ∃ z : Label, z.m = m ∧ WilliamsSSE.SSE z.matrix Y := by
  obtain ⟨a,u,_⟩ := exhaustive (by omega) Y e
  exact ⟨fromVector h a,rfl,by rw [from_matrix];exact u⟩

end Label

end WilliamsSSE.Paper.Fast.Materialize
end
