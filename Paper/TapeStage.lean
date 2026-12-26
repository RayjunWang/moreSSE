import Paper.TapeTrail

/-! # An index and an accumulator for a bounded scan -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
namespace Bit
variable {s t r : List (X → ℕ)} {c d : X → ℕ} {m : ℕ}

def before (s : List (X → ℕ)) (d : X → ℕ) (u : X → ℕ → ℕ) : List (Stage d → ℕ) :=
  remaining :: tick :: prev u :: s.map (· ∘ base)

def later (s : List (X → ℕ)) (d : X → ℕ) (u : X → ℕ → ℕ) : List (Stage d → ℕ) :=
  (fun y => remaining y-1) :: (fun y => tick y+1) :: after u :: s.map (· ∘ base)

theorem stage_walk (s : List (X → ℕ)) (d : X → ℕ) (u : X → ℕ → ℕ) (x : X) :
    Trail base (before s d u) (later s d u) x
      (d x::0::u x 0::atX s x) (0::d x::u x (d x)::atX s x) := by
  let path := Trail base (before s d u) (later s d u) x
  have w (i : ℕ) (e : i≤d x) : path (d x::0::u x 0::atX s x)
      ((d x-i)::i::u x i::atX s x) := by
    induction i with
    | zero => exact .stop _
    | succ i ih =>
      let y : Stage d := ⟨x,⟨i,e⟩⟩
      have a : atX (before s d u) y=(d x-i)::i::u x i::atX s x := by
        simp [atX,before,y,base,remaining,tick,prev,Function.comp_def]
      have b : atX (later s d u) y=(d x-(i+1))::(i+1)::u x (i+1)::atX s x := by
        simp [atX,later,y,base,remaining,tick,after,Function.comp_def,Nat.sub_sub]
      refine (ih (by omega)).join ?_
      rw [← a,← b]
      exact .take y rfl (by rw [a,first];omega) (.stop _)
  simpa using w (d x) le_rfl

theorem tick_bound (a : Small n d) : Small (n ∘ base) (tick (d:=d)) :=
  (a.after base).mono fun y => y.2.isLt.le

theorem remaining_bound (a : Small n d) : Small (n ∘ base) (remaining (d:=d)) :=
  (a.after base).mono fun _ => Nat.sub_le .. 

theorem Work.nextStage {u : X → ℕ → ℕ} (h : Safe n s) (a : Small n d)
    (w : Small (n ∘ base) (prev (d:=d) u))
    (v : Easy (n ∘ base) (tick::prev u::s.map (· ∘ base)) (after (d:=d) u)) :
    Work (n ∘ base) (before s d u) (later s d u) := by
  have hs := h.extend (base (d:=d))
  have i := tick_bound a
  have j := v.run ((hs.cons w).cons i)
  have k := j.thenDo (((Work.drop hs (prev u)).under tick).under (after u))
  have q := k.thenDo (Work.flip _ v.bound i)
  exact ((q.thenDo (Work.inc i (hs.cons v.bound))).under _).thenDo
    (Work.dec (remaining_bound a) ((hs.cons v.bound).cons (i.add (.const 1)))
      (fun y => Nat.sub_pos_of_lt y.2.isLt))

end Bit

end WilliamsSSE.Paper.Machine
end
