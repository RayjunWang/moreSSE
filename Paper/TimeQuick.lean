import Paper.TimeReserve

/-! # Polynomial-time functions on lists of registers -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {s t r : List (X → ℕ)} {c d : X → ℕ} {m : ℕ}

namespace Work

theorem countAt (v : Small n f) (h : Safe n s) {u : Bool} (z : ∀ x, Legal u (f x)) :
    Work n (f::s) ((fun x => changeBy u (f x))::s) := by
  obtain ⟨k,d,e⟩ := widthBound v
  have q : Work n (f::(fun _ => 0)::s) ((fun x => changeBy u (f x))::(fun _ => 0)::s) :=
    ⟨count u,_,((Tiny.const 8).mul d).add (.const 7),
      fun x => Fast.count_step (z x) (e x)⟩
  exact ((insert h).under _).thenDo (q.thenDo ((free h).under _))

theorem inc (v : Small n f) (h : Safe n s) : Work n (f::s) ((fun x => f x+1)::s) :=
  countAt (u:=true) v h (fun _ => Or.inl rfl)

theorem dec (v : Small n f) (h : Safe n s) (z : ∀ x, 0<f x) :
    Work n (f::s) ((fun x => f x-1)::s) :=
  countAt (u:=false) v h (fun x => Or.inr (z x))

end Work

structure Quick (n : X → ℕ) (s : List (X → ℕ)) (f : X → ℕ) : Prop where
  bound : Small n f
  run : Safe n s → Work n s (f::s)

namespace Quick

theorem congr (v : Quick n s f) (e : ∀ x, f x=g x) : Quick n s g := funext e ▸ v

theorem extend (v : Quick n s f) (u : Y → X) (h : Safe n s) :
    Quick (n ∘ u) (s.map (· ∘ u)) (f ∘ u) :=
  ⟨v.bound.after u,fun _ => (v.run h).extend u⟩

theorem next (v : Quick n s f) (g : X → ℕ) : Quick n (g::s) f :=
  ⟨v.bound,fun h => ((v.run h.tail).under g).thenDo (.flip _ h.head v.bound)⟩

theorem here (h : Small n f) : Quick n (f::s) f :=
  ⟨h,fun v => Work.copy v.tail h⟩

theorem inc (v : Quick n s f) : Quick n s (fun x => f x+1) :=
  ⟨v.bound.add (.const 1),fun h => (v.run h).thenDo (.inc v.bound h)⟩

theorem lit (c : ℕ) : Quick n s (fun _ => c) := by
  induction c with
  | zero => exact ⟨.const 0,fun h => .insert h⟩
  | succ c ih => exact ih.inc

theorem only (v : Quick n [f] g) (h : Small n f) : Work n [f] [g] :=
  (v.run ((Safe.empty n).cons h)).thenDo ((Work.drop (.empty n) h).under _)

theorem compose (v : Quick n s f) (w : Quick n [f] g) : Quick n s g :=
  ⟨w.bound,fun h => (v.run h).thenDo ((w.only v.bound).lift h v.bound w.bound)⟩

theorem letIn (v : Quick n s f) (w : Quick n (f::s) g) : Quick n s g :=
  ⟨w.bound,fun h => ((v.run h).thenDo (w.run (h.cons v.bound))).thenDo
    ((Work.drop h v.bound).under _)⟩

end Quick

end WilliamsSSE.Paper.Fast
end
