import Paper.AddressDigits
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Algebra.Order.Ring.Int

/-! # Compact addresses for signed entries -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Address
variable {q k m n N s : ℕ} {α : Type}

def base (N : ℕ) := 2*N+1

def store (N : ℕ) (a : ℤ) : Fin (base N) :=
  if h : |a| ≤ (N:ℤ) then
    ⟨(a+N).toNat,by unfold base; rw [abs_le] at h;omega⟩ else
    ⟨0,by unfold base;omega⟩

theorem store_read (a : ℤ) (h : |a| ≤ (N:ℤ)) : ((store N a).val:ℤ) - N = a := by
  rw [store,dif_pos h]
  simp only
  rw [abs_le] at h
  omega

abbrev Box (k N : ℕ) := Fin (base N ^ k)

def save (N : ℕ) (e : α ≃ Fin k) (f : α → ℤ) : Box k N :=
  label (base N) k (fun i => store N (f (e.symm i)))

def cell (e : α ≃ Fin k) (b : Box k N) (i : α) : ℤ :=
  (digit (base N) (e i).val b.val:ℤ) - N

theorem cell_bound (e : α ≃ Fin k) (b : Box k N) (i : α) : |cell e b i| ≤ (N:ℤ) := by
  have l := bound (e i).val b.val (show 0 < base N by unfold base;omega)
  rw [cell,abs_le]
  unfold base at *
  omega

theorem cell_read (e : α ≃ Fin k) (f : α → ℤ) (p : ∀ i, |f i| ≤ (N:ℤ)) (i : α) :
    cell e (save N e f) i = f i := by
  simp only [cell,save,label,read,Equiv.symm_apply_apply]
  exact store_read _ (p i)

end WilliamsSSE.Paper.Address
