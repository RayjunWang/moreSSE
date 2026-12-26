import Paper.TapeTrack
import Mathlib.Data.Fintype.BigOperators

/-! # The number of configurations bounds the number of executed gates -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
namespace Bit
variable {Q : Type} {k m i j x y l d : ℕ}
variable {M : Device Q k} {a b c : Point Q k}

def Within.pack (h : Within m a) : Q × (Fin (k+1) → Fin (m+1)) :=
  (a.1,fun i => ⟨a.2 i,Nat.lt_succ_of_le (h i)⟩)

theorem Within.pack_injective (h : Within m a) (w : Within m b) (e : h.pack=w.pack) :
    a=b :=
  Prod.ext (show h.pack.1=w.pack.1 from congrArg Prod.fst e) (funext fun i => congrArg (fun p => (p.2 i).val) e)

theorem Track.time [Fintype Q] (h : Track M m d a b) (halt : M.step b=none) :
    d < Fintype.card Q * (m+1)^(k+1) := by
  have r (i : Fin (d+1)) : ∃ c, Track M m i.val c b := h.suffix (Nat.le_of_lt_succ i.isLt)
  choose p u using r
  let f := fun i => (u i).left.pack
  have v : Function.Injective f := by
    intro i j e
    have z := Within.pack_injective _ _ e
    have q := u i
    rw [z] at q
    exact Fin.ext (q.unique (u j) halt halt).1
  have w := Fintype.card_le_of_injective _ v
  simp at w
  exact w

theorem Track.expTime [Fintype Q] (h : Track M m d a b) (halt : M.step b=none)
    (z : m<2^l) : d < 2^(Fintype.card Q + l*(k+1)) := by
  rw [pow_add,pow_mul]
  exact (h.time halt).trans_le (Nat.mul_le_mul Nat.lt_two_pow_self.le
    (Nat.pow_le_pow_left z _))

end Bit

end WilliamsSSE.Paper.Machine
end
