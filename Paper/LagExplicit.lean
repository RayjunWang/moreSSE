import Paper.LagLength

/-! # Both lag bounds with a single explicitly given exponent -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ShortLag
open Matrix Williams Williams.Components
variable {A B : Square} {b n k : ℕ}

theorem certificates (a : size A+size B≤n) {p : Prop}
    {U : Matrix (Fin A.1) (Fin B.1) ℕ} {V : Matrix (Fin B.1) (Fin A.1) ℕ}
    (t : Lag A.2 B.2 U V k) (h : p → Realizes A.2 B.2 U) :
    Witness A B (polynomial n) p := by
  have i : size A ≤ n := by omega
  have j : size B ≤ n := by omega
  obtain ⟨d,X,Y,r,g,m,w⟩ := shorten ((order A).trans i) ((order B).trans j) (input i) (input j) t
  refine ⟨d,X,Y,r,g,m,fun u => ?_⟩
  obtain ⟨k,l⟩ := w (h u)
  exact ⟨k,by rw [← commute m.left];exact l⟩

def Both (A B : Square) (b : ℕ) :=
  (ShiftEquivalent A B → ∃ d, 0<d ∧ d≤2^b ∧ AtLag A B d) ∧
  (SSE A B → ∃ d X Y, 0<d ∧ d≤2^b ∧ Lag A.2 B.2 X Y d ∧
    ∃ a, Action.Word A.2 B.2 (X*B.2^a))

theorem explicit (a : size A+size B≤n) : Both A B (polynomial n) := by
  constructor
  · rintro ⟨k,_,h⟩
    obtain ⟨U,V,l⟩ := (WilliamsSSE.lag_iff A B k).mp h
    obtain ⟨d,X,Y,p,g,t,_⟩ := certificates a (p:=False) l False.elim
    exact ⟨d,p,g,(WilliamsSSE.lag_iff A B d).mpr ⟨X,Y,t⟩⟩
  · intro e
    obtain ⟨U,u⟩ := word_of_sse ((finite_chain A B).mp e)
    obtain ⟨k,V,z,_⟩ := Actions.inverse_word u
    obtain ⟨d,X,Y,p,g,t,h⟩ := certificates a (p:=True) z (fun _ => Actions.word u)
    exact ⟨d,X,Y,p,g,t,h trivial⟩

end WilliamsSSE.Paper.ShortLag
end
