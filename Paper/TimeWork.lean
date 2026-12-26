import Paper.TimeSize

/-! # Uniform list programs with polynomial running times -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {s t r : List (X → ℕ)} {c d : X → ℕ} {m : ℕ}

def Work (n : X → ℕ) (s t : List (X → ℕ)) :=
  ∃ p : Cmd, ∃ b : X → ℕ, Tiny n b ∧ ∀ x, Tick (b x) p (atX s x) (atX t x)

namespace Work

theorem refl (n : X → ℕ) (s : List (X → ℕ)) : Work n s s :=
  ⟨.skip,_,Tiny.const 1,fun _ => .skip⟩

theorem extend (v : Work n s t) (u : Y → X) :
    Work (fun y => n (u y)) (s.map (· ∘ u)) (t.map (· ∘ u)) := by
  obtain ⟨p,c,h,k⟩ := v
  exact ⟨p,_,h.after u,fun y => by simpa [atX,Function.comp_def] using k (u y)⟩

theorem thenDo (v : Work n s t) (w : Work n t r) : Work n s r := by
  obtain ⟨p,c,h,k⟩ := v
  obtain ⟨q,d,h',l⟩ := w
  exact ⟨.seq p q,_,(h.add h').add (.const 1),fun x => .seq (k x) (l x)⟩

theorem under (v : Work n s t) (f : X → ℕ) : Work n (f::s) (f::t) := by
  obtain ⟨p,c,h,k⟩ := v
  exact ⟨p.under,c,h,fun x => (k x).under _⟩

theorem pad (v : Work n (s++[fun _ => 0]) (t++[fun _ => 0])) : Work n s t := by
  obtain ⟨p,c,h,k⟩ := v
  exact ⟨p,c,h,fun x => .pad (by simpa [atX] using k x)⟩

end Work

end WilliamsSSE.Paper.Fast
end
