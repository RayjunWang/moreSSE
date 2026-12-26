import Paper.RegisterReach

/-! # A deterministic system of rooted paths in a finite graph -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset
variable {r m k d : X → ℕ} {I J : X → Type}
variable {A : ∀ x, Numbers (I x)} {u w : ∀ x, I x} {S : ∀ x, I x → Prop}
variable {g : ∀ x, I x → I x → Prop}
open Search

section
variable {V : Type} (A : Numbers V) (E : V → V → Prop) (i j : V)

open Classical in
def follow (m : ℕ) : V :=
  if i=j then i else A.select i (fun x => Next E i x ∧ Path E m x j)

def position (m : ℕ) : ℕ → V
  | 0 => i
  | r+1 => follow A E (position m r) j (m-(r+1))

theorem follow_self (m : ℕ) : follow A E i i m=i := by simp [follow]

theorem follow_path {m : ℕ} (e : Path E (m+1) i j) :
    Next E i (follow A E i j m) ∧ Path E m (follow A E i j m) j := by
  classical
  by_cases q : i=j
  · subst j
    rw [follow_self]
    exact ⟨.inl rfl,Search.idle ..⟩
  rw [follow,if_neg q]
  rw [add_comm] at e
  obtain ⟨x,b,c⟩ := e.split
  exact (A.select_spec i (p:=fun z => Next E i z ∧ Path E m z j)
    ⟨x,Search.one.mp b,c⟩).1

theorem position_next {m k : ℕ} (e : Path E m i j) (t : k<m) :
    Next E (position A E i j m k) (position A E i j m (k+1)) ∧
    Path E (m-(k+1)) (position A E i j m (k+1)) j := by
  induction k with
  | zero =>
    rw [position,position]
    apply follow_path
    rwa [show m-(0+1)+1=m by omega]
  | succ k ih =>
    have p := (ih (by omega)).2
    rw [show position A E i j m (k+1+1) =
      follow A E (position A E i j m (k+1)) j (m-(k+1+1)) from by rw [position]]
    apply follow_path
    rwa [show m-(k+1+1)+1=m-(k+1) by omega]

theorem position_end {m : ℕ} (e : Path E m i j) : position A E i j m m=j := by
  cases m with
  | zero => exact Search.zero.mp e
  | succ m =>
    have r := (position_next A E i j e (Nat.lt_succ_self m)).2
    rwa [Nat.sub_self,Search.zero] at r

theorem position_self (m k : ℕ) : position A E i i m k=i := by
  induction k with
  | zero => rfl
  | succ k ih => rw [position,ih,follow_self]

end

end WilliamsSSE.Paper.Machine
end
