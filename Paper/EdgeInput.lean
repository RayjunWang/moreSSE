import Paper.ProgramPrimitive
import Paper.RegisterCost

/-!
# A view of two signed rectangles and one requested period
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.EdgeCoordinate
open Primrec Machine
open WilliamsSSE.Signed (Digits)

abbrev Input := ℕ × ℕ × ℕ × Digits × Digits

def m (x : Input) := x.1
def n (x : Input) := x.2.1
def j (x : Input) := x.2.2.1
def width (x : Input) := j x + 1
def cells (x : Input) : List (List ℕ) :=
  [x.2.2.2.1.1, x.2.2.2.1.2, x.2.2.2.2.1, x.2.2.2.2.2]
def size (x : Input) := m x + n x + width x + ((cells x).map List.sum).sum
def tag (x : Input) := Nat.pair (m x) (Nat.pair (n x) (j x))
def tape (x : Input) (i : ℕ) := ((cells x).getD i.unpair.1 []).getD i.unpair.2 0

def view : View Input where
  size := size
  tag := tag
  bound :=
    Small.pair (Small.identity.mono (fun x => by unfold size; omega))
      (Small.pair (Small.identity.mono (fun x => by unfold size; omega))
        (Small.identity.mono (fun x => by unfold size width; omega)))
  env x := [fun i y => tape x i = y]

theorem total {α : Type} {xs : List α} (f : α → ℕ) (d : α) (e : f d = 0) (i : ℕ) :
    f (xs.getD i d) ≤ (xs.map f).sum := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hi : i < xs.length
  · rw [List.getElem?_eq_getElem hi]
    exact List.le_sum_of_mem (List.mem_map.mpr ⟨_, List.getElem_mem hi, rfl⟩)
  · simp [List.getElem?_eq_none (Nat.le_of_not_lt hi), e]

theorem smallCell (k : ℕ) (x : Input) (i : ℕ) :
    ((cells x).getD k []).getD i 0 ≤ size x := by
  have l : ((cells x).getD k []).getD i 0 ≤ ((cells x).getD k []).sum := by
    simpa using total (xs := (cells x).getD k []) (fun a => a) 0 rfl i
  exact l.trans ((total (xs := cells x) List.sum [] rfl k).trans (Nat.le_add_left ..))

end WilliamsSSE.Paper.EdgeCoordinate
end
