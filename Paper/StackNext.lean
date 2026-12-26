import Paper.StackBits

/-! # Computing one transition and discarding the original inputs -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
namespace Bit
variable {s t r : List (X → ℕ)} {c d : X → ℕ} {m : ℕ}
variable {M H : X → ℕ} {p : Term}
open Nat (pair)
open ShortLag (digits)

theorem Work.erase (h : Safe n s) : Work n s [] := by
  induction s with
  | nil => exact refl .. 
  | cons _ _ ih => exact (drop h.tail _).thenDo (ih h.tail)

theorem Easy.both (p : Easy n s f) (q : Easy n s g) (h : Safe n s) :
    Work n s [f,g] :=
  ((q.run h).thenDo ((p.next _).run (h.cons q.bound))).thenDo
    (((Work.erase h).under g).under f)

theorem Easy.only (p : Easy n s f) (h : Safe n s) : Work n s [f] :=
  (p.run h).thenDo ((Work.erase h).under f)

theorem Live.update (v : Safe (n ∘ Live.x) (inputs M H)) :
    Work (n ∘ Live.x) (inputs M H) (outputs M H) := by
  have a : Easy (n ∘ Live.x) (inputs M H) (fun r => r.now.control) := Easy.here v.head
  have b : Easy (n ∘ Live.x) (inputs M H) (fun r => aux (M r.x) r.now) :=
    (Easy.here v.tail.head).next _
  have c : Easy (n ∘ Live.x) (inputs M H) (fun r => M r.x) :=
    b.left.congr fun _ => by simp [aux]
  have h : VisibleState (n ∘ Live.x) (inputs M H) Live.now :=
    ⟨a,b.right.left.congr fun _ => by simp [aux],b.right.right.congr fun _ => by simp [aux]⟩
  have w := h.step c
  exact w.control.both (c.pair (w.env.pair w.value)) v

theorem interpreter (a : Small n M) (z : Small n (fun x => 2^H x))
    {v : ℕ} (h : ∀ x, Walk (M x) (H x) (picture [v] [] (f x)) (picture [] [] (g x))) :
    Work n [fun _ => pack [v],fun x => pair (M x) (pair 0 (f x))]
      [fun _ => 0,fun x => pair (M x) (pair 0 (g x))] :=
  Work.loop (o:=Live.x) (Live.update (live_bounds a z)) (fun x => (h x).trail) (fun _ => rfl)

end Bit

end WilliamsSSE.Paper.Machine
end
