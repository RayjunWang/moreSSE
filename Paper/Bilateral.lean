import SSE

/-!
# Two-sided shifts given by a one-step alphabet

The alphabet may be empty. No hypothesis on the occurrence of a
symbol in a bi-infinite sequence is made.
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy
open scoped Classical

structure Graph where
  V : Type
  [finite : Fintype V]
  edge : V → V → Prop

attribute [instance] Graph.finite

abbrev Graph.X (G : Graph) := {x : ℤ → G.V // ∀ i : ℤ, G.edge (x i) (x (i+1))}

variable {G H K : Graph}

def shift (x : G.X) (k : ℤ) : G.X :=
  ⟨fun i => x.val (k+i), fun i => by
    simpa only [add_assoc] using x.property (k+i)⟩

theorem shift_zero (x : G.X) : shift x 0 = x :=
  Subtype.ext (funext fun i => by simp only [shift, zero_add])

theorem shift_add (x : G.X) (k j : ℤ) : shift x (k+j) = shift (shift x k) j :=
  Subtype.ext (funext fun i => by simp only [shift, add_assoc])

theorem shift_at (x : G.X) (k : ℤ) : (shift x k).val 0 = x.val k := by
  simp only [shift, add_zero]

def Window (m n : ℕ) (x y : G.X) : Prop :=
  ∀ i : ℤ, -(m:ℤ) ≤ i → i ≤ n → x.val i = y.val i

theorem Window.zero {m n : ℕ} {x y : G.X} (h : Window m n x y) : x.val 0 = y.val 0 :=
  h 0 (by omega) (by omega)

structure Code (G H : Graph) where
  e : G.X ≃ H.X
  time : ∀ (x : G.X) (k : ℤ), e (shift x k) = shift (e x) k

namespace Code

def ident (G : Graph) : Code G G where
  e := Equiv.refl _
  time _ _ := rfl

def inv (C : Code G H) : Code H G where
  e := C.e.symm
  time x k := by
    apply C.e.injective
    rw [Equiv.apply_symm_apply, C.time, Equiv.apply_symm_apply]

def comp (C : Code G H) (D : Code H K) : Code G K where
  e := C.e.trans D.e
  time x k := by
    change D.e (C.e _) = shift (D.e (C.e x)) k
    rw [C.time,D.time]

def Reads (C : Code G H) (m n : ℕ) : Prop :=
  ∀ x y : G.X, Window m n x y → (C.e x).val 0 = (C.e y).val 0

theorem Reads.at_time {C : Code G H} {m n : ℕ} (h : C.Reads m n)
    (x y : G.X) (k : ℤ) (w : Window m n (shift x k) (shift y k)) :
    (C.e x).val k = (C.e y).val k := by
  have u := h _ _ w
  rwa [C.time, C.time, shift_at, shift_at] at u

end Code

end WilliamsSSE.Paper.Conjugacy
end
