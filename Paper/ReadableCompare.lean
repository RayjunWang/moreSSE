import Paper.ReadableMultiply

/-! # Sign comparison and subtraction by complementation -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
variable {i j : X → ℕ} {S : X → Prop} {u : X → ℕ → ℕ}
open Finset

theorem plus_complement (f n : ℕ) :
    (∑ i ∈ range n, 2^i * (1-digit f i))+f%2^n+1=2^n := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [sum_range_succ,residue_step,pow_succ]
    have h := digit_le f n
    rcases Nat.eq_zero_or_pos (digit f n) with e|e
    · rw [e,Nat.sub_zero,mul_zero,mul_one]
      omega
    · rw [show digit f n=1 by omega,Nat.sub_self,mul_one,mul_zero]
      omega

theorem Read.complement (p : Read Γ f) (q : Can Γ a) (e : ∀ x, f x < 2^a x) :
    Read Γ (fun x => 2^a x-f x) := by
  have h : Stream Γ a (fun x i => 2^i*(1-digit (f x) i)) := by
    intro Y Δ v i t _
    exact ((Can.lit 1).sub (p.access v t)).read.shl t
  refine ((h.sum q).add (.lit 1)).congr fun x => ?_
  have r := plus_complement (f x) (a x)
  rw [Nat.mod_eq_of_lt (e x)] at r
  omega

theorem top {n x : ℕ} (e : x<2^n+2^n) : digit x n = 0 ↔ x<2^n := by
  refine ⟨fun t => ?_,digit_zero⟩
  have h := residue_step x n
  have y := Nat.mod_lt x (by simp : 0<2^n)
  rw [Nat.mod_eq_of_lt (by rw [pow_succ,mul_two];exact e : x < 2^(n+1)),t] at h
  omega

theorem Read.both (p : Read Γ f) (q : Read Γ g) :
    ∃ a, Can Γ a ∧ ∀ x, f x<2^a x ∧ g x<2^a x := by
  obtain ⟨m,r,o⟩ := p.width
  obtain ⟨n,t,u⟩ := q.width
  exact ⟨_,r.add t,fun x =>
    ⟨(o x).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)),
     (u x).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..))⟩⟩

theorem Read.lt (p : Read Γ f) (q : Read Γ g) : Test Γ (fun x => f x < g x) := by
  obtain ⟨k,c,b⟩ := p.both q
  have v := p.add (q.complement c fun x => (b x).2)
  apply (v.get c).zero.congr
  intro x
  obtain ⟨h,t⟩ := b x
  rw [top (by omega)]
  omega

theorem Read.le (p : Read Γ f) (q : Read Γ g) : Test Γ (fun x => f x ≤ g x) :=
  (q.lt p).not.congr fun _ => not_lt

theorem Read.eq (p : Read Γ f) (q : Read Γ g) : Test Γ (fun x => f x=g x) :=
  ((p.le q).and (q.le p)).congr fun _ => le_antisymm_iff.symm

theorem Read.sub (p : Read Γ f) (q : Read Γ g) : Read Γ (fun x => f x-g x) := by
  obtain ⟨k,c,b⟩ := p.both q
  have v := p.add (q.complement c fun x => (b x).2)
  refine (Read.ite (q.le p) (v.low c) (.lit 0)).congr fun x => ?_
  obtain ⟨h,t⟩ := b x
  split
  next e =>
    rw [show f x+(2^k x-g x)=2^k x+(f x-g x) from by omega,Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
  next e => omega

theorem Read.small (p : Read Γ f) (s : Small Γ.size f) (r : Can Γ Γ.size) :
    Can Γ f := by
  obtain ⟨q,e⟩ := s
  have a := (Can.lit 2).pow (r.polynomial q) ⟨q,fun _ => le_rfl⟩
  apply Can.supplied e a
  intro Y Δ v i k _
  exact (p.pull v).eq k.read

end WilliamsSSE.Paper.Machine
end
