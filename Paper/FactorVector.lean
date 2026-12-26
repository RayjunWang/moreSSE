import Paper.FactorSymbol

/-! # The explicit encoder and its label -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Factorial
open Williams WilliamsSSE.Bridge Polynomial
open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Symbols
variable {N n j m k : ℕ} {u v z : Z} {R : Type} [CommRing R]

def digits (v : SG.Vector N) := (List.ofFn (fun i => List.replicate (v i).val i.val)).flatten

def fold : List ℕ → Z
  | [] => 0
  | j::t => plus X (X^j) (fold t)

def code (v : SG.Vector N) := fold (digits (-v))

theorem runs (j : ℕ) (b : 0 < j) :
    price N (X^j) = (rot N j)⁻¹ := by
  have u : read N (X^j) = geometric (tau N * tau N ^ j) N := by
    rw [read,map_pow,show reduce N X = tau N from rfl,mul_comm]
  rw [price,u,map_pow,Symbols.rotation_symbol N j b,inv_inv]
  rfl

theorem positive (v : SG.Vector N) (i : ℕ) (h : i ∈ digits v) : 0 < i := by
  rw [digits,List.mem_flatten] at h
  obtain ⟨l,e,t⟩ := h
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp e
  obtain ⟨ne,rfl⟩ := List.mem_replicate.mp t
  have w := (v j).isLt
  omega

theorem fold_price (hn : 0 < N) (t : List ℕ) (h : ∀ i ∈ t, 0 < i) :
    price N (fold t) =
      (Layers.encode hn (-(t.map (fun i => Dilation.generator N (i+1))).sum)).val := by
  induction t with
  | nil => simp [fold,price_zero,Layers.encode_zero]
  | cons i t ih =>
    have hi := h i (by simp)
    have a : (1:Fin (i+1)).val = 1 := by
      change 1 % (i+1) = 1
      exact Nat.mod_eq_of_lt (by omega)
    rw [fold,price_plus,runs i hi,ih (fun j u => h j (by simp [u])),
      List.map_cons,List.sum_cons,neg_add,Layers.encode_add,Subgroup.coe_mul,
      Layers.encode_neg hn (Dilation.generator N _),Subgroup.coe_inv,
      Dilation.generator,Layers.encode_rotation,a,pow_one]

theorem sum_digits (v : SG.Vector N) :
    ((digits v).map (fun i => Dilation.generator N (i+1))).sum = v := by
  rw [digits,List.map_flatten,List.sum_flatten,List.map_map,List.map_ofFn]
  simpa only [Function.comp_apply,List.map_replicate,List.sum_replicate,
    Fin.sum_ofFn] using (Dilation.decompose v).symm

theorem label (hn : 0 < N) (v : SG.Vector N) :
    price N (code v) = (Layers.encode hn v).val := by
  rw [code,fold_price hn _ (positive _),sum_digits,neg_neg]

theorem length (v : SG.Vector N) : (digits v).length ≤ N*N := by
  rw [digits,List.length_flatten,List.map_ofFn]
  rw [Fin.sum_ofFn]
  apply le_trans (b:=∑ _ : Fin N, N)
  · apply Finset.sum_le_sum
    intro i _
    change (List.replicate (v i).val i.val).length ≤ N
    rw [List.length_replicate]
    exact (v i).isLt.le.trans i.isLt
  simp

end WilliamsSSE.Paper.Factorial
end
