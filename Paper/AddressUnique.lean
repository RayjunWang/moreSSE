import Paper.AddressBox

/-! # Uniqueness of the counters, also when no coordinates are present -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Address
variable {q k m n N s : ℕ} {α : Type}
open Matrix Forms
variable {X Y : Tuple (Option (Fin s)) n} {A B : Forms.Square n}

theorem pack_read (x : Fin (q^k)) (f : Fin k → Fin q)
    (h : ∀ i, (f i).val = digit q i.val x.val) : pack q k f = x.val := by
  induction k with
  | zero =>
    rw [pack]
    have e := lt_of_lt_of_eq x.isLt (pow_zero q)
    omega
  | succ k ih =>
    have e := lt_of_lt_of_eq x.isLt (pow_succ q k)
    have p : 0 < q := Nat.pos_of_mul_pos_left (Nat.zero_le _ |>.trans_lt e)
    let y : Fin (q^k) := ⟨x.val / q,(Nat.div_lt_iff_lt_mul p).mpr e⟩
    have w : ∀ i : Fin k, (Fin.tail f i).val = digit q i.val y.val := by
      intro i
      rw [show Fin.tail f i = f i.succ from rfl,h i.succ,Fin.val_succ,digit]
    rw [pack,h 0,Fin.val_zero,digit,ih y (Fin.tail f) w]
    exact Nat.mod_add_div ..

theorem save_cell (e : α ≃ Fin k) (b : Box k N) : save N e (cell e b) = b := by
  apply Fin.ext
  apply pack_read
  intro i
  have z := store_read _ (cell_bound e b (e.symm i))
  conv_rhs at z => rw [cell,Equiv.apply_symm_apply]
  omega

theorem addr_tuple (b : Node s n N) : addr N (tuple b) = b :=
  save_cell (index s n) b

theorem code_matrix (a : Label n N) : code N (matrix a) = a :=
  save_cell (pair n) a

end WilliamsSSE.Paper.Address
