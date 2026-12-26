import Paper.TapeExchange

/-! # Uniform programs on a fixed list of stacks -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
namespace Bit
variable {s t r : List (X → ℕ)} {c d : X → ℕ} {m : ℕ}

def atX (s : List (X → ℕ)) (x : X) := s.map (· x)

@[simp] theorem atX_cons (f : X → ℕ) (s : List (X → ℕ)) (x : X) :
    atX (f::s) x=f x::atX s x := rfl

@[simp] theorem atX_length (s : List (X → ℕ)) (x : X) : (atX s x).length=s.length := by
  simp [atX]

def Safe (n : X → ℕ) (s : List (X → ℕ)) := ∀ f ∈ s, Small n f

theorem Safe.cons (hs : Safe n s) (hf : Small n f) : Safe n (f::s) := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl|e
  · exact hf
  exact hs _ e

theorem Safe.tail (hs : Safe n (f::s)) : Safe n s :=
  fun g h => hs g (List.mem_cons_of_mem _ h)

theorem Safe.head (hs : Safe n (f::s)) : Small n f := hs _ List.mem_cons_self

theorem Safe.empty (n : X → ℕ) : Safe n [] := by simp [Safe]

def Work (n : X → ℕ) (s t : List (X → ℕ)) :=
  ∃ p : Cmd, ∃ b : X → ℕ, Small n b ∧ ∀ x, Exec (b x) p (atX s x) (atX t x)

namespace Work

theorem refl (n : X → ℕ) (s : List (X → ℕ)) : Work n s s :=
  ⟨.skip,_,Small.const 0,fun _ => .skip⟩

theorem extend (v : Work n s t) (u : Y → X) :
    Work (fun y => n (u y)) (s.map (· ∘ u)) (t.map (· ∘ u)) := by
  obtain ⟨p,c,h,k⟩ := v
  exact ⟨p,_,h.after u,fun y => by simpa [atX,Function.comp_def] using k (u y)⟩

theorem thenDo (v : Work n s t) (w : Work n t r) : Work n s r := by
  obtain ⟨p,c,h,k⟩ := v
  obtain ⟨q,d,h',l⟩ := w
  exact ⟨.seq p q,_,h.add h',fun x =>
    .seq ((k x).mono (Nat.le_add_right ..)) ((l x).mono (Nat.le_add_left ..))⟩

theorem under (v : Work n s t) (f : X → ℕ) : Work n (f::s) (f::t) := by
  obtain ⟨p,c,h,k⟩ := v
  exact ⟨p.under,c,h,fun x => (k x).under _⟩

theorem pad (v : Work n (s++[fun _ => 0]) (t++[fun _ => 0])) : Work n s t := by
  obtain ⟨p,c,h,k⟩ := v
  exact ⟨p,c,h,fun x => .pad (by simpa [atX] using k x)⟩

end Work

end Bit

end WilliamsSSE.Paper.Machine
end
