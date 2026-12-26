import Paper.TimeVectorLoop
import Paper.MinorBits

/-! # Encoding a rectangular array row by row -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open ShortLag (digits)
open Machine.Binary
open Finset
open Matrix
variable {m k : X → ℕ} {A B : ∀ x, Matrix (Fin (m x)) (Fin (n x)) ℤ}
variable {H : ∀ x, Matrix (Fin (n x)) (Fin (n x)) ℤ}

def buffer {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℤ) :=
  encode (fun i => vector (M i)) 0

theorem Entries.rowAt (p : Entries Γ A) {i : ∀ x, Fin (m x)} (t : Index Γ i) :
    Values Γ (fun x => A x (i x)) := by
  intro Y Δ v j u
  exact p v (t.pull v) u

theorem Entries.build (p : Entries Γ A) (r : Brief Γ m) (s : Brief Γ n) :
    Can Γ (fun x => buffer (A x)) := by
  apply r.encode (Can.lit 0)
  intro Y Δ v i t
  exact ((p.pull v).rowAt t).build (s.pull v)

theorem Entries.decode (r : Brief Γ m) (s : Brief Γ n) (p : Can Γ fun x => buffer (A x)) :
    Entries Γ A := by
  intro Y Δ v i j t k
  have z : Can Δ fun y => vector (A (v y) (i y)) := (p.pull v).field (r.pull v) t
  exact (Values.decode (u:=fun y => A (v y) (i y)) (s.pull v) z).get k

theorem bounded_buffer (r : Tiny a m) (s : Tiny a n) (t : Tiny a b)
    (h : ∀ x, Pivot.Small (b x) (A x)) :
    Small a (fun x => buffer (A x)) := by
  let f : Positions m → X := Sigma.fst
  have j : Small (a ∘ f) (fun z => vector (A z.1 z.2)) :=
    bounded_values (m:=fun z : Positions m => n z.1) (u:=fun z => A z.1 z.2) (s.after f) (t.bound.after f)
      (fun z => h z.1 z.2)
  obtain ⟨g,w,e⟩ := tiny_envelope (u:=fun x i => vector (A x i)) j
  exact small_encode r w (.const 0) e

theorem Entries.limit (p : Entries Γ A) (r : Brief Γ m) (s : Brief Γ n) :
    ∃ a, Short Γ a ∧ ∀ x, Pivot.Small (a x) (A x) := by
  let v := origin r.can
  let w := origin (s.can.pull v)
  obtain ⟨P,h⟩ := (p (v.comp w) ((Query.slot r.can).pull w)
    (Query.slot (s.can.pull v))).abs.bound
  exact ⟨_,⟨P,fun _ => le_rfl⟩,fun x i j => h ⟨⟨x,i⟩,j⟩⟩

end WilliamsSSE.Paper.Fast
end
