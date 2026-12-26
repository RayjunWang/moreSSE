import Paper.CollectDerivations

/-! # The monoid of words modulo enumerated equalities -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.CentralWord
open Williams Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation

def book (N : ℕ) : Setoid Script where
  r := Derived N
  iseqv := ⟨Derived.refl N, Derived.symm, Derived.trans⟩

abbrev Classes (N : ℕ) := Quotient (book N)
def mark (N : ℕ) (u : Script) : Classes N := Quotient.mk (book N) u

variable {N : ℕ} {u v : Script}

theorem mark_eq : mark N u = mark N v ↔ Derived N u v :=
  ⟨Quotient.exact,Quotient.sound (s := book N)⟩

def multiply (N : ℕ) (a b : Classes N) : Classes N := by
  refine Quotient.lift₂ (fun x y => mark N (x ++ y)) ?_ a b
  intro x y x' y' h g
  exact mark_eq.mpr (Derived.product h g)

instance wordMonoid (N : ℕ) : Monoid (Classes N) where
  one := mark N []
  mul := multiply N
  one_mul a := by
    induction a using Quotient.inductionOn with
    | _ u => rfl
  mul_one a := by
    induction a using Quotient.inductionOn with
    | _ u => exact congrArg (mark N) (List.append_nil u)
  mul_assoc a b c := by
    induction a using Quotient.inductionOn with
    | _ u =>
      induction b using Quotient.inductionOn with
      | _ v =>
        induction c using Quotient.inductionOn with
        | _ w => exact congrArg (mark N) (List.append_assoc u v w)

theorem mark_mul (N : ℕ) (u v : Script) : mark N (u ++ v) = mark N u * mark N v := rfl

def present (N : ℕ) (a : RingAt N) : Terms := (onto N a).choose

theorem represented (N : ℕ) (a : RingAt N) : value N (present N a) = a :=
  (onto N a).choose_spec

def atom (i j : ℕ) (a : RingAt N) := mark N (letter i j (present N a))

theorem atom_code (N i j : ℕ) (a : Terms) :
    atom i j (value N a) = mark N (letter i j a) :=
  mark_eq.mpr (derive_equal i j (represented N (value N a)))

theorem atom_diag (i : ℕ) (a : RingAt N) : atom i i a = 1 :=
  mark_eq.mpr (derive_diag N i _)

theorem atom_zero (N i j : ℕ) : atom i j (0 : RingAt N) = 1 := by
  rw [← nil_value N, atom_code]
  exact mark_eq.mpr (derive_zero N i j)

theorem atom_sum (i j : ℕ) (a b : RingAt N) :
    atom i j (a+b) = atom i j a * atom i j b := by
  by_cases e : i = j
  · subst j
    rw [atom_diag,atom_diag,atom_diag,one_mul]
  obtain ⟨x,rfl⟩ := onto N a
  obtain ⟨y,rfl⟩ := onto N b
  rw [← plus_value,atom_code,atom_code,atom_code,← mark_mul]
  exact mark_eq.mpr (derive_add N x y e)

end WilliamsSSE.Paper.CentralWord
end
