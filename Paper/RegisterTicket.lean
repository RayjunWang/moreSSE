import Paper.RegisterDirect

/-! # One code for the two directions of a local change of basis -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
open Address (Label Node tuple matrix)
open Forms (rational)
variable {s n N d : ℕ} {w : Option (Fin s) → ℤ} {u v : Node s n N}

abbrev Ticket (n N : ℕ) := Fin 2 × Fin 2 × Label n N × Label n N

def tickets (n N : ℕ) : Numbers (Ticket n N) :=
  let q := Numbers.fin (Address.labels n N)
  (Numbers.fin 2).pair ((Numbers.fin 2).pair (q.pair q))

def blank (n N : ℕ) : Ticket n N :=
  let t : Label n N := ⟨0,by unfold Address.base;positivity⟩
  (0,0,t,t)

namespace Ticket
variable {t : Ticket n N}

def scale (t : Ticket n N) (d : ℕ) := if t.2.1=0 then 1 else d
def first (t : Ticket n N) := matrix t.2.2.1
def second (t : Ticket n N) := matrix t.2.2.2

def ok (t : Ticket n N) (w : Option (Fin s) → ℤ) (d : ℕ) (u v : Node s n N) : Prop :=
  if t.1=0 then Local.Direct w d N (scale t d) (tuple u) (tuple v) (first t) (second t)
  else Local.Direct w d N (scale t d) (tuple v) (tuple u) (first t) (second t)

def go (t : Ticket n N) (d : ℕ) :=
  if t.1=0 then rational n (first t) else Local.divide (scale t d) (second t)

def back (t : Ticket n N) (d : ℕ) :=
  if t.1=0 then Local.divide (scale t d) (second t) else rational n (first t)

theorem adj (h : ok t w d u v) :
    Local.Adj w d N (tuple u) (tuple v) (go t d) (back t d) := by
  unfold ok at h
  unfold go back
  split
  next e => rw [if_pos e] at h;exact Or.inl ⟨_,_,_,h,rfl,rfl⟩
  next e => rw [if_neg e] at h;exact Or.inr ⟨_,_,_,h,rfl,rfl⟩

theorem direct {P Q : Local.Mat n}
    (h : Local.Directs w d N (tuple u) (tuple v) P Q) :
    ∃ i : Fin 2, ∃ a b : Label n N,
      Local.Direct w d N (if i=0 then 1 else d) (tuple u) (tuple v) (matrix a) (matrix b) ∧
      rational n (matrix a)=P ∧ Local.divide (if i=0 then 1 else d) (matrix b)=Q := by
  obtain ⟨δ,A,B,h,rfl,rfl⟩ := h
  obtain ⟨i,l⟩ : ∃ i : Fin 2, (if i=0 then 1 else d)=δ := by
    rcases h.allowed with e|e
    · exact ⟨0,e.symm⟩
    exact ⟨1,e.symm⟩
  refine ⟨i,Address.code N A,Address.code N B,?_⟩
  rw [Address.matrix_code h.small,Address.matrix_code h.back,l]
  exact ⟨h,rfl,rfl⟩

theorem realize {P Q : Local.Mat n} (h : Local.Adj w d N (tuple u) (tuple v) P Q) :
    ∃ t : Ticket n N, ok t w d u v ∧ go t d=P ∧ back t d=Q := by
  rcases h with h|h
  · obtain ⟨i,a,b,h₀,h₁,h₂⟩ := direct h
    exact ⟨(0,i,a,b),h₀,h₁,h₂⟩
  · obtain ⟨i,a,b,h₀,h₁,h₂⟩ := direct h
    exact ⟨(1,i,a,b),h₀,h₂,h₁⟩
end Ticket

end WilliamsSSE.Paper.Machine
end
