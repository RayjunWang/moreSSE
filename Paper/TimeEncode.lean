import Paper.TimeFields

/-! # Building variable-length records, from the last field back to the first -/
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
variable {m : X → ℕ} {u : ∀ x, Fin (m x) → ℕ}

theorem Brief.encode (p : Brief Γ m) (q : Can Γ f)
    (w : ∀ {Y : Type} {Δ : View Y} (v : Query Δ Γ) {i : ∀ y, Fin (m (v y))},
      Index Δ i → Can Δ (fun y => u (v y) (i y))) :
    Can Γ (fun x => Machine.Binary.encode (u x) (f x)) := by
  let E x := Machine.Binary.encode (u x) (f x)
  let S (x : X) (i : ℕ) := drop (E x) (m x-i)
  have r : Small Γ.size E := series_bound (u:=u) p q w
  refine (p.can.fold (u:=S) p.short ?_ ⟨_,r,fun _ _ _ => drop_le ..⟩ ?_).congr
    (fun x => by simp [E,S,drop])
  · exact q.congr fun x => (drop_encode (u x) (f x)).symm
  intro Y Δ v i t h a
  let j (y : Y) : Fin (m (v y)) := ⟨m (v y)-(i y+1),by have := h y;omega⟩
  have k : Index Δ j := (p.can.pull v).sub (t.add (.lit 1))
  refine ((w v k).push a).congr fun y => ?_
  have e : m (v y)-i y=(j y).val+1 := by
    have := h y
    dsimp [j]
    omega
  unfold S E
  rw [e]
  exact (drop_at _ _ (j y)).symm

end WilliamsSSE.Paper.Fast
end
