import Paper.Bilateral

/-!
# Composition of finite-window codes
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy
open scoped Classical
variable {G H K : Graph} {m n a b : ℕ}

theorem Code.Reads.compose {C : Code G H} {D : Code H K}
    (h : C.Reads m n) (g : D.Reads a b) : (C.comp D).Reads (m+a) (n+b) := by
  intro x y w
  apply g
  intro i l r
  apply h.at_time
  intro j p q
  exact w (i+j) (by omega) (by omega)

def BlockEquivalent (G H : Graph) : Prop :=
  ∃ C : Code G H, (∃ m n, C.Reads m n) ∧ (∃ a b, C.inv.Reads a b)

namespace BlockEquivalent

theorem refl (G : Graph) : BlockEquivalent G G :=
  ⟨Code.ident G, ⟨0, 0, fun _ _ w => w.zero⟩, ⟨0, 0, fun _ _ w => w.zero⟩⟩

theorem symm (e : BlockEquivalent G H) : BlockEquivalent H G := by
  obtain ⟨C,h,g⟩ := e
  exact ⟨C.inv,g,h⟩

theorem trans (e : BlockEquivalent G H) (f : BlockEquivalent H K) : BlockEquivalent G K := by
  obtain ⟨C, ⟨m,n,h⟩, ⟨a,b,g⟩⟩ := e
  obtain ⟨D, ⟨i,j,r⟩, ⟨k,l,p⟩⟩ := f
  exact ⟨C.comp D, ⟨_,_,h.compose r⟩, ⟨_,_,p.compose g⟩⟩

end BlockEquivalent

theorem commute_int (e : G.X ≃ H.X)
    (h : ∀ x, e (shift x 1) = shift (e x) 1) (x : G.X) (k : ℤ) :
    e (shift x k) = shift (e x) k := by
  induction k using Int.induction_on with
  | zero => rw [shift_zero,shift_zero]
  | succ i ih => rw [shift_add, h, ih, ← shift_add]
  | pred i ih =>
    have r (v : G.X) : shift (shift v (-↑i-1)) 1 = shift v (-↑i) := by
      rw [← shift_add, sub_add_cancel]
    have h1 := h (shift x (-↑i-1))
    rw [r, ih] at h1
    calc
      _ = shift (shift (e (shift x (-↑i-1))) 1) (-1) := by
        rw [← shift_add, add_neg_cancel, shift_zero]
      _ = _ := by rw [← h1, ← shift_add, sub_eq_add_neg]

end WilliamsSSE.Paper.Conjugacy
end
