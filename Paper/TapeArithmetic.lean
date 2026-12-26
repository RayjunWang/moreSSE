import Paper.TapeCount

/-! # Using counters with no permanent scratch registers -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
namespace Bit
variable {s t r : List (X → ℕ)} {c d : X → ℕ} {m : ℕ}

namespace Work

theorem countAt (v : Small n f) (h : Safe n s) {u : Bool} (z : ∀ x, Legal u (f x)) :
    Work n (f::s) ((fun x => changeBy u (f x))::s) := by
  have q : Work n (f::(fun _ => 0)::s) ((fun x => changeBy u (f x))::(fun _ => 0)::s) :=
    ⟨count u,_,((Small.const 2).mul v).add (.const 1),
      fun x => Exec.count_step (z x) le_rfl⟩
  exact ((insert h).under _).thenDo (q.thenDo ((free h).under _))

theorem inc (v : Small n f) (h : Safe n s) : Work n (f::s) ((fun x => f x+1)::s) :=
  countAt (u:=true) v h (fun _ => Or.inl rfl)

theorem dec (v : Small n f) (h : Safe n s) (z : ∀ x, 0<f x) :
    Work n (f::s) ((fun x => f x-1)::s) :=
  countAt (u:=false) v h (fun x => Or.inr (z x))

end Work

theorem Safe.extend (h : Safe n s) (u : Y → X) :
    Safe (n ∘ u) (s.map (· ∘ u)) := by
  intro g e
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp e
  exact (h _ hf).after u

structure Easy (n : X → ℕ) (s : List (X → ℕ)) (f : X → ℕ) : Prop where
  bound : Small n f
  run : Safe n s → Work n s (f::s)

namespace Easy

theorem congr (v : Easy n s f) (e : ∀ x, f x=g x) : Easy n s g := funext e ▸ v

theorem extend (v : Easy n s f) (u : Y → X) (h : Safe n s) :
    Easy (n ∘ u) (s.map (· ∘ u)) (f ∘ u) :=
  ⟨v.bound.after u,fun _ => (v.run h).extend u⟩

theorem next (v : Easy n s f) (g : X → ℕ) : Easy n (g::s) f :=
  ⟨v.bound,fun h => ((v.run h.tail).under g).thenDo (.flip _ h.head v.bound)⟩

theorem here (h : Small n f) : Easy n (f::s) f :=
  ⟨h,fun v => Work.copy v.tail h⟩

theorem inc (v : Easy n s f) : Easy n s (fun x => f x+1) :=
  ⟨v.bound.add (.const 1),fun h => (v.run h).thenDo (.inc v.bound h)⟩

theorem lit (c : ℕ) : Easy n s (fun _ => c) := by
  induction c with
  | zero => exact ⟨.const 0,fun h => .insert h⟩
  | succ c ih => exact ih.inc

end Easy

end Bit

end WilliamsSSE.Paper.Machine
end
