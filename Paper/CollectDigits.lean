import Paper.CollectSymbol
import Mathlib.Data.List.GetD

/-! # Canonical digit lists with a zero first coordinate -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.CentralWord
open Williams Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation

variable {N : ℕ}

/-- Read the i-th digit, discarding entries outside the interval 0 to i. -/
def number (z : List ℕ) (i : ℕ) :=
  if z.getD i 0 ≤ i then z.getD i 0 else 0

theorem number_lt (z : List ℕ) (i : ℕ) : number z i < i+1 := by
  unfold number
  split <;> omega

def vector (N : ℕ) (z : List ℕ) : SG.Vector N :=
  fun i => ⟨number z i.val,number_lt z i.val⟩

def digits (v : SG.Vector N) := List.ofFn (fun i : Fin N => (v i).val)
def normalize (N : ℕ) (z : List ℕ) := (List.range N).map (number z)

theorem vector_digits (v : SG.Vector N) : vector N (digits v) = v := by
  funext i
  apply Fin.ext
  have h : i.val < (digits v).length := by simp [digits]
  change number (digits v) i.val = _
  rw [number,List.getD_eq_getElem _ _ h]
  unfold digits at h ⊢
  rw [List.getElem_ofFn]
  exact if_pos (Nat.le_of_lt_succ (v i).isLt)

theorem digits_vector (N : ℕ) (z : List ℕ) :
    normalize N z = digits (vector N z) := by
  apply List.ext_getElem
  · simp [normalize,digits]
  intro i h g
  simp [normalize,digits,vector]

theorem digits_injective : Function.Injective (digits (N := N)) := by
  intro x y e
  rw [← vector_digits x,← vector_digits y,e]

def copies (a : Script) : ℕ → Script
  | 0 => []
  | m+1 => copies a m ++ a

theorem copies_value (h : 0 < N) (i n : ℕ) :
    run N (copies (slot N i) n) =
      (Layers.encode h (n • Cycles.generator N (i+1))).val := by
  induction n with
  | zero =>
    rw [zero_smul,Layers.encode_zero]
    rfl
  | succ n ih =>
    rw [copies,run_append,ih,slot_value h,succ_nsmul,Layers.encode_add,Subgroup.coe_mul]

def form (N : ℕ) (z : List ℕ) (b : ℕ) : Script :=
  (List.range b).flatMap (fun i => copies (slot N i) (number z i))

theorem form_value (h : 0 < N) (z : List ℕ) (b : ℕ) :
    run N (form N z b) = (Layers.encode h
      (∑ i ∈ Finset.range b, number z i • Cycles.generator N (i+1))).val := by
  induction b with
  | zero =>
    rw [Finset.range_zero,Finset.sum_empty,Layers.encode_zero]
    rfl
  | succ n ih =>
    have e : form N z (n+1) = form N z n ++ copies (slot N n) (number z n) := by
      simp [form,List.range_succ]
    rw [e,run_append,ih,copies_value h,Finset.sum_range_succ,Layers.encode_add,
      Subgroup.coe_mul]

def representative (N : ℕ) (z : List ℕ) := form N z N

theorem rep_value (h : 0 < N) (z : List ℕ) :
    run N (representative N z) = (Layers.encode h (Cycles.weighted (vector N z))).val := by
  rw [representative,form_value h,← Fin.sum_univ_eq_sum_range]
  rfl

end WilliamsSSE.Paper.CentralWord
end
