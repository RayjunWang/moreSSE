import Paper.TimeLoop

/-! # Scanning a polynomial range with a polynomial-bit accumulator -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {s t r : List (X → ℕ)} {c d : X → ℕ} {m : ℕ}

theorem Work.nextStage {u : X → ℕ → ℕ} (h : Safe n s) (a : Small n d)
    (w : Small (n ∘ base) (prev (d:=d) u))
    (v : Quick (n ∘ base) (tick::prev u::s.map (· ∘ base)) (after (d:=d) u)) :
    Work (n ∘ base) (before s d u) (later s d u) := by
  have hs := h.extend (base (d:=d))
  have i := tick_bound a
  have j := v.run ((hs.cons w).cons i)
  have k := j.thenDo (((Work.drop hs w).under tick).under (after u))
  have q := k.thenDo (Work.flip _ v.bound i)
  exact ((q.thenDo (Work.inc i (hs.cons v.bound))).under _).thenDo
    (Work.dec (remaining_bound a) ((hs.cons v.bound).cons (i.add (.const 1)))
      (fun y => Nat.sub_pos_of_lt y.2.isLt))

namespace Quick

theorem fold (v : Quick n s d) (small : Tiny n d) {u : X → ℕ → ℕ} (z : Quick n s (fun x => u x 0))
    (c : Small n b) (k : ∀ x i, i≤d x → u x i≤b x)
    (r : Safe n s → Quick (n ∘ base) (cells s d u) (prev u) →
      Quick (n ∘ base) (cells s d u) tick →
      Quick (n ∘ base) (cells s d u) (after u)) :
    Quick n s (fun x => u x (d x)) := by
  have endBound : Small n (fun x => u x (d x)) := c.mono (fun x => k x _ le_rfl)
  refine ⟨endBound,fun h => ?_⟩
  have p : Small (n ∘ base) (prev (d:=d) u) :=
    (c.after base).mono (fun y => k _ _ y.2.isLt.le)
  have a := r h ((here p).next _) (here (tick_bound v.bound))
  have w : Work n (d::(fun _ => 0)::(fun x => u x 0)::s)
      ((fun _ => 0)::d::(fun x => u x (d x))::s) :=
    by
      apply Work.loop small (Work.nextStage h v.bound p a)
        (fun x i => (d x-i)::i::u x i::atX s x)
      · intro x
        simp
      · intro x
        simp
      · exact fun _ => rfl
      · intro y
        exact Nat.ne_of_gt (Nat.sub_pos_of_lt y.2.isLt)
      · intro y
        simp [atX,before,base,remaining,tick,prev,Function.comp_def]
      · intro y
        simp [atX,later,base,remaining,tick,after,Function.comp_def,Nat.sub_sub]
  have i := (z.run h).thenDo (.insert (h.cons z.bound))
  have j := ((v.next (fun x => u x 0)).next (fun _ => 0)).run
    ((h.cons z.bound).cons (.const _))
  exact ((i.thenDo j).thenDo w).thenDo
    ((Work.free ((h.cons endBound).cons v.bound)).thenDo (Work.drop (h.cons endBound) v.bound))

theorem inside (v : Quick n s f) (h : Safe n s) {u : X → ℕ → ℕ} :
    Quick (n ∘ base) (cells s d u) (f ∘ base) :=
  ((v.extend _ h).next _).next _

end Quick

end WilliamsSSE.Paper.Fast
end
