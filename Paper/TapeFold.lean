import Paper.TapeStage

/-! # Bit programs for bounded folds -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
namespace Bit
variable {s t r : List (X → ℕ)} {c d : X → ℕ} {m : ℕ}

abbrev cells (s : List (X → ℕ)) (d : X → ℕ) (u : X → ℕ → ℕ) : List (Stage d → ℕ) :=
  tick :: prev u :: s.map (· ∘ base)

namespace Easy

theorem fold (v : Easy n s d) {u : X → ℕ → ℕ} (z : Easy n s (fun x => u x 0))
    (c : Small n b) (k : ∀ x i, i≤d x → u x i≤b x)
    (r : Safe n s → Easy (n ∘ base) (cells s d u) (prev u) →
      Easy (n ∘ base) (cells s d u) tick →
      Easy (n ∘ base) (cells s d u) (after u)) :
    Easy n s (fun x => u x (d x)) := by
  have endBound : Small n (fun x => u x (d x)) := c.mono (fun x => k x _ le_rfl)
  refine ⟨endBound,fun h => ?_⟩
  have p : Small (n ∘ base) (prev (d:=d) u) :=
    (c.after base).mono (fun y => k _ _ y.2.isLt.le)
  have a := r h ((here p).next _) (here (tick_bound v.bound))
  have w : Work n (d::(fun _ => 0)::(fun x => u x 0)::s)
      ((fun _ => 0)::d::(fun x => u x (d x))::s) :=
    Work.loop (o:=base) (Work.nextStage h v.bound p a) (stage_walk s d u) (fun _ => rfl)
  have i := (z.run h).thenDo (.insert (h.cons z.bound))
  have j := ((v.next (fun x => u x 0)).next (fun _ => 0)).run
    ((h.cons z.bound).cons (.const _))
  exact ((i.thenDo j).thenDo w).thenDo
    ((Work.free ((h.cons endBound).cons v.bound)).thenDo (Work.drop (h.cons endBound) _))

theorem inside (v : Easy n s f) (h : Safe n s) {u : X → ℕ → ℕ} :
    Easy (n ∘ base) (cells s d u) (f ∘ base) :=
  ((v.extend _ h).next _).next _

end Easy

end Bit

end WilliamsSSE.Paper.Machine
end
