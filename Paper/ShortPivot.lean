import Paper.ShortColumns
import Paper.ShortTickets

/-!
# The elementary pivot preserves the vertex and the prescribed edge number
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ShortEdges
open Williams Williams.Components WilliamsSSE.Bridge WilliamsSSE.Signed WilliamsSSE.Paper
open Matrix Polynomial Periods Decoration
open scoped Fin.CommRing Fin.NatCast
variable {m n l d : ℕ} {A : Mat m m} {B : Mat n n} {g : Fin m → Fin n}
variable {R : Mat m n} {live : Fin m → Prop} {name : Fin m → Fin n → ℕ → ℕ}

variable [NeZero d]

theorem pivot_site (t : Rows g live R B name) (s : Copies g live A R)
    (x : Point d B) (i : Fin d) :
    g ((t.pack.pivot s.pack x).val i).1 = (x.val i).1 :=
  (gate_eq.mp (t.pack.split x i).2.1.isLt).2.1

theorem pivot_local (t : Rows g live R B name) (s : Copies g live A R)
    (x : Point d B) (i : Fin d) :
    ((t.pack.pivot s.pack x).val i).2 = (t.pack.split x i).2.2.val := by
  let y := t.pack.pivot s.pack x
  have h : (s.pack.split y i).2.1.val = (t.pack.split x i).2.2.val := by
    change (s.pack.read (t.pack.pivot s.pack x) i).a = _
    rw [Packing.pivot_read]
    rfl
  exact (s.key _ _ ⟨(y.val i).2,y.property i⟩).symm.trans h

theorem pivot_name (t : Rows g live R B name) (s : Copies g live A R)
    (x : Point d B) (i : Fin d) :
    let y := t.pack.pivot s.pack x
    name (y.val i).1 (g (y.val (i+1)).1) (y.val i).2 = (x.val i).2 := by
  dsimp only
  rw [pivot_site t s x (i+1),pivot_local t s x i]
  exact t.key _ _ ⟨(x.val i).2,x.property i⟩

end WilliamsSSE.Paper.ShortEdges
end
