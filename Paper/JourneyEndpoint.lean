import Paper.JourneyCall

/-! # Candidate endpoints after compression -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Williams Williams.PositiveDelay
namespace Journey
variable {m n r k l b d i j : ℕ} {F G H : Board m}

abbrev Goal := ∀ r : ℕ, Board r → Prop
abbrev Candidate (m b : ℕ) := Fin (m+1) × Point m b × Point m b

def ids (m b : ℕ) : Numbers (Candidate m b) :=
  (Numbers.fin (m+1)).pair ((keys m b).pair (keys m b))

def Valid (p : Prop) (Q : Goal) (F : Board m) (r : Fin (m+1)) (i j : Point m b) :=
  let e : r.val≤m := Nat.le_of_lt_succ r.isLt
  let G := leading (dest j) e
  dest i=F ∧ dest j=pad e e G ∧ Relation.ReflTransGen (Edge p) i j ∧ Q _ G

theorem valid {p : Prop} {Q : Goal}
    (g : ∃ r, ∃ e : r ≤ m, ∃ T : Board r, Q r T ∧ Found p b F (pad e e T)) :
    ∃ v : Candidate m b, Valid p Q F v.1 v.2.1 v.2.2 := by
  obtain ⟨r,e,T,u,i,j,a,c,h⟩ := g
  refine ⟨(⟨r,Nat.lt_succ_of_le e⟩,i,j),a,?_,h,?_⟩
  · change dest j=pad e e (leading (dest j) e)
    rw [c,leading_pad]
  change Q r (leading (dest j) e)
  rwa [c,leading_pad]

end Journey

end WilliamsSSE.Paper.Machine
end
