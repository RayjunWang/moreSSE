import Paper.RegisterBounds

/-! # Reading an exponentially long integer -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
variable {i j : X → ℕ} {S : X → Prop} {u : X → ℕ → ℕ}
open Finset

def digit (x i : ℕ) := x / 2^i % 2

theorem digit_le (x i : ℕ) : digit x i ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0<2))

theorem digit_zero {x i : ℕ} (h : x<2^i) : digit x i=0 := by
  simp [digit,Nat.div_eq_of_lt h]

theorem residue_step (x i : ℕ) : x%2^(i+1) = x%2^i+2^i*digit x i := by
  rw [pow_succ,Nat.mod_mul];rfl

theorem digit_build (x n : ℕ) : (∑ j ∈ range n, 2^j*digit x j) = x%2^n := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih => rw [sum_range_succ,ih,residue_step]

theorem Can.shr (h : Can Γ f) (k : Can Γ i) :
    Can Γ (fun x => f x/2^i x) := by
  refine k.fold (u:=fun x j => f x/2^j) (h.congr fun x => by simp)
    ⟨_,h.bound,fun _ _ _ => Nat.div_le_self ..⟩ ?_
  intro Y Δ v l _ _ s
  exact (s.div (.lit 2)).congr fun y => by rw [Nat.div_div_eq_div_mul,pow_succ]

theorem Can.get (h : Can Γ f) (k : Can Γ i) :
    Can Γ (fun x => digit (f x) (i x)) := (h.shr k).mod (.lit 2)

def Access (Γ : View X) (f : X → ℕ) :=
  ∀ {Y : Type} {Δ : View Y} (v : Query Δ Γ) {j : Y → ℕ}, Can Δ j →
    Can Δ (fun y => digit (f (v y)) (j y))

def Width (Γ : View X) (f : X → ℕ) :=
  ∃ k, Can Γ k ∧ ∀ x, f x<2^k x

structure Read (Γ : View X) (f : X → ℕ) : Prop where
  width : Width Γ f
  access : Access Γ f

theorem Can.read (p : Can Γ f) : Read Γ f :=
  ⟨⟨_,p,fun _ => Nat.lt_two_pow_self⟩,fun v _ s => (p.pull v).get s⟩

theorem Width.pull (h : Width Γ f) (v : Query Δ Γ) :
    Width Δ (fun y => f (v y)) := by
  obtain ⟨k,a,b⟩ := h
  exact ⟨_,a.pull v,fun y => b (v y)⟩

theorem Width.mono (h : Width Γ f) (e : ∀ x, g x ≤ f x) : Width Γ g := by
  obtain ⟨k,a,b⟩ := h
  exact ⟨_,a,fun x => (e x).trans_lt (b x)⟩

theorem Read.pull (p : Read Γ f) (v : Query Δ Γ) :
    Read Δ (fun y => f (v y)) :=
  ⟨p.width.pull v,fun w _ s => p.access (v.comp w) s⟩

theorem Read.get (p : Read Γ f) (k : Can Γ i) :
    Can Γ (fun x => digit (f x) (i x)) := p.access (Query.id Γ) k

theorem Read.congr (p : Read Γ f) (e : ∀ x, f x = g x) : Read Γ g := funext e ▸ p

theorem Read.lit (c : ℕ) : Read Γ (fun _ => c) := (Can.lit c).read

theorem Read.ite (s : Test Γ S) [DecidablePred S] (h : Read Γ f) (k : Read Γ g) :
    Read Γ (fun x => if S x then f x else g x) := by
  obtain ⟨a,c,r⟩ := h.width
  obtain ⟨b,d,t⟩ := k.width
  refine ⟨⟨_,s.ite c d,?_⟩,?_⟩
  · intro x
    simp only
    split
    · exact r x
    · exact t x
  intro Y Δ v i p
  exact ((s.pull v).ite (h.access v p) (k.access v p)).congr fun y => by simp only;split <;> rfl

end WilliamsSSE.Paper.Machine
end
