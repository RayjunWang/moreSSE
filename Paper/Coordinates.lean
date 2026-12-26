import Paper.Rotations

/-!
# Compatible cyclic coordinates

The subgroup below is the actual relative kernel in the stable
Steinberg group. The d-th coordinate is sent to the d-cycle word.
Compatibility with every smaller truncation is proved on those words.
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Layers
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open WilliamsSSE.Detection
open Finset

variable {N M : ℕ}

def relativeGroup (N : ℕ) (h : 0 < N) : Subgroup (St (RingAt N)) where
  carrier := {x | Relative (aug h) x}
  one_mem' := ⟨map_one _,map_one _⟩
  mul_mem' := by
    intro a b ha hb
    change Relative (aug h) a at ha
    change Relative (aug h) b at hb
    exact ⟨by rw [map_mul,ha.1,hb.1,one_mul],by rw [map_mul,ha.2,hb.2,one_mul]⟩
  inv_mem' := by
    intro a ha
    change Relative (aug h) a at ha
    exact ⟨by rw [map_inv,ha.1,inv_one],by rw [map_inv,ha.2,inv_one]⟩

variable (h : 0 < N)

instance relative_comm : _root_.CommGroup (relativeGroup N h) where
  __ := (inferInstance : _root_.Group (relativeGroup N h))
  mul_comm x y := Subtype.ext ((kernel_central x.property.1 y.val).eq)

def cycleClass (i : Fin N) : relativeGroup N h :=
  ⟨rot N i.val,rot_relative _ _ h⟩

def encode (a : SG.Vector N) : relativeGroup N h :=
  ∏ i, cycleClass h i ^ (a i).val

theorem component_add (i : Fin N) (a b : Fin (i.val+1)) :
    cycleClass h i ^ (a+b).val = cycleClass h i ^ a.val * cycleClass h i ^ b.val := by
  apply Subtype.ext
  rw [Subgroup.coe_mul,Subgroup.coe_pow,Subgroup.coe_pow,Subgroup.coe_pow,← pow_add,
    Fin.val_add]
  change rot N i.val ^ ((a.val+b.val) % (i.val+1)) = rot N i.val ^ (a.val+b.val)
  by_cases e : i.val = 0
  · simp [e,rot]
  have ho := rotation_order (Nat.pos_of_ne_zero e) i.isLt
  simpa only [ho] using pow_mod_orderOf (rot N i.val) (a.val+b.val)

theorem encode_add (a b : SG.Vector N) :
    encode h (a+b) = encode h a * encode h b := by
  simp only [encode,Pi.add_apply,component_add,prod_mul_distrib]

theorem encode_rotation (j : ℕ) (v : Fin (j+1)) :
    (encode h (SG.rotation N (j+1) v)).val = rot N j ^ v.val := by
  by_cases hj : j < N
  · unfold encode
    rw [prod_eq_single (⟨j,hj⟩ : Fin N)]
    · rw [Subgroup.coe_pow]
      have he : SG.rotation N (j+1) v ⟨j,hj⟩ = v := by simp [SG.rotation,SG.transfer]
      rw [he]
      rfl
    · intro b _ hne
      have hn : j+1 ≠ b.val+1 := fun e =>
        hne (Fin.ext (Nat.add_right_cancel e).symm)
      have he : SG.rotation N (j+1) v b = 0 := dif_neg hn
      rw [he,Fin.val_zero,pow_zero]
    · exact fun hn => False.elim (hn (mem_univ _))
  · rw [SG.outside _ _ (by omega),rot_late (by omega),one_pow]
    simp [encode]

theorem encode_amount (l : ℕ) (d : Digits 1 l) :
    (encode h (amount N l d)).val = combine N 1 l d := by
  induction l with
  | zero => simp [amount,combine,encode]
  | succ l ih => rw [amount,combine,encode_add,Subgroup.coe_mul,encode_rotation,ih]

theorem vectors_card (N : ℕ) : Nat.card (SG.Vector N) = N.factorial := by
  rw [SG.Vector,Nat.card_pi]
  simp only [Nat.card_fin]
  rw [Fin.prod_univ_eq_prod_range (fun t => t+1),prod_range_add_one_eq_factorial]

theorem onto : Function.Surjective (encode h) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ N from h)
  intro x
  obtain ⟨d,he⟩ := all_rotations l x.property
  exact ⟨amount (1+l) l d,Subtype.ext ((encode_amount h _ d).trans he)⟩

theorem encode_bijective : Function.Bijective (encode h) :=
  (Nat.bijective_iff_surjective_and_card _).mpr
    ⟨onto h,(vectors_card N).trans (exact_size N h).symm⟩

def coordinates : Multiplicative (SG.Vector N) ≃* relativeGroup N h where
  toFun a := encode h a.toAdd
  invFun x := Multiplicative.ofAdd ((Equiv.ofBijective _ (encode_bijective h)).symm x)
  left_inv a := congrArg Multiplicative.ofAdd
    ((Equiv.ofBijective _ (encode_bijective h)).symm_apply_apply a.toAdd)
  right_inv x := (Equiv.ofBijective _ (encode_bijective h)).apply_symm_apply x
  map_mul' a b := encode_add h a.toAdd b.toAdd

theorem amount_project {N M : ℕ} (h : N ≤ M) (l : ℕ) (d : Digits 1 l) :
    SG.project h (amount M l d) = amount N l d := by
  induction l with
  | zero => rw [amount,amount,map_zero]
  | succ l ih => rw [amount,amount,map_add,SG.project_rotation,ih]

theorem truncate (hM : 0 < M) (le : N ≤ M) (v : SG.Vector M) :
    push (downgrade le) (encode hM v).val = (encode h (SG.project le v)).val := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ M from hM)
  obtain ⟨d,he⟩ := all_rotations l (encode hM v).property
  have hv : amount (1+l) l d = v := (encode_bijective hM).1
    (Subtype.ext ((encode_amount hM l d).trans he))
  rw [← hv,amount_project,encode_amount,encode_amount,combine_push]

end WilliamsSSE.Paper.Layers
end
