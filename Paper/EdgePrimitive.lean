import Paper.EdgeQueries

/-!
# Primitive recursion for a single coordinate of the signed edge character
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.EdgeCoordinate
open Primrec Machine
open WilliamsSSE.Signed (Digits)

def value (x : Input) : ℕ :=
  ((SG.rule (width x)).cost (WilliamsSSE.Signed.read (m x) (n x) x.2.2.2.1)
    (WilliamsSSE.Signed.read (n x) (m x) x.2.2.2.2) ⟨j x, Nat.lt_succ_self _⟩).val

theorem primitive : Primrec value := by
  have p := matrix (a := m) cols 0 1 (d := fun x => x.2.2.2.1) (fun _ => rfl)
  have q := matrix (a := n) rows 2 3 (d := fun x => x.2.2.2.2) (fun _ => rfl)
  exact extract ((Colors.cost p q rows cols period short).get
    (i := fun x => ⟨j x, Nat.lt_succ_self _⟩) coord)

end WilliamsSSE.Paper.EdgeCoordinate
end
