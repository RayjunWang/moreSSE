import Paper.ClippedFeeds

/-!
# Tabulating the part of a row visible to a clipped program
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Primrec
variable {α β : Type} [Primcodable α] [Primcodable β]

def snapshot (b : ℕ) (h : ℕ → ℕ) : List ℕ := (List.range (2^b + 1)).map h

theorem snapshot_read (b : ℕ) (h : ℕ → ℕ) (i : ℕ) (hi : i ≤ 2^b) :
    (snapshot b h).getD i 0 = h i := by
  have e : i < (snapshot b h).length := by simpa [snapshot] using Nat.lt_succ_of_le hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem e]
  simp [snapshot]

theorem snapshot_prim {b : α → ℕ} (hb : Primrec b) {h : α → ℕ → ℕ}
    (hh : Primrec₂ h) : Primrec fun x => snapshot (b x) (h x) :=
  list_map (list_range.comp (nat_add.comp (raise_prim.comp (Primrec.const 2) hb)
    (Primrec.const 1))) hh

def Term.frame (w : Term) (b : ℕ) (F : Feed) (a : ℕ) (u : ℕ → ℕ) (i j : ℕ) : ℕ :=
  w.clipped b (stack u F) (Nat.pair a (Nat.pair i j))

def Term.nextRow (w : Term) (b : ℕ) (F : Feed) (a : ℕ) (z : ℕ × List ℕ) : List ℕ :=
  snapshot b (w.frame b F a (fun i => z.2.getD i 0) z.1)

theorem Term.nextRow_eq (w : Term) (b : ℕ) (F : Feed) (a i : ℕ) :
    snapshot b (pages (w.frame b F a) (i+1)) =
    w.nextRow b F a (i, snapshot b (pages (w.frame b F a) i)) := by
  unfold Term.nextRow
  apply congrArg (snapshot b)
  funext j
  exact w.locality (Nearby.push (F := F) (G := F) (fun _ _ _ => rfl)
    (fun t h => (snapshot_read b _ t h).symm)) _

end WilliamsSSE.Paper.Machine
end
