import Paper.RegisterSubproduct

/-! # Bit access to a long noncommutative product -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix
variable {u : ∀ x, ℕ → Board (n x)}

theorem Matrices.product (p : Can Γ a) (s : Can Γ n) (h : Matrices Γ a u) :
    Entries Γ fun x => word (u x) 0 (a x) := by
  obtain ⟨b,c,t⟩ := h.width p s
  let V (x : X) := paddedWord (u x) (a x)
  let D (x : X) (l k : ℕ) := k+2^l ≤ 2^levels (a x)
  let R (x : X) (l k : ℕ) := word (V x) k (2^l)
  apply Entries.congr (A:=fun x => R x (levels (a x)) 0) _ (fun _ => word_padded ..)
  refine Entries.cells (I:=fun _ => ℕ) (addr:=fun _ => id) (u:=R) (f:=fun _ => 0)
    (D:=D) p.levels p.upper.bound s (p.upper.add (.lit 1))
    (((s.add c).mul p.upper).add (.lit 1)) (.lit 0)
    (fun _ => (zero_add _).le) (fun _ => Function.injective_id) ?_ ?_
  · intro x l k y d
    refine ⟨Nat.lt_succ_of_le ((Nat.le_add_right ..).trans d),fun i j => ?_⟩
    apply (word_limit _ (t x) k (2^l) i j).trans_lt
    exact Nat.pow_lt_pow_right (by decide)
      (Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) y)))
  intro Y Δ v l i y j d e prior
  apply Entries.branch y.zero
  · let m := Query.incl Δ fun z => l z=0
    refine (h.pad p (v.comp m) (j.pull m)).congr ?_
    intro z
    change V (v z) (i z) = word (V (v z)) (i z) (2^l z)
    rw [z.property,pow_zero,word_one]
  · let m := Query.incl Δ fun z => l z≠0
    have y₀ (z) : 0<l (m z) := Nat.pos_of_ne_zero z.property
    have a₀ (z) := levels_step (y₀ z) (d (m z))
    have q := (p.upper.pull (v.comp m)).bound
    have y₁ := (Can.lit 2).pow ((y.pull m).sub (.lit 1))
      (q.mono fun z => Nat.pow_le_pow_right (by decide)
        ((Nat.sub_le _ _).trans (d (m z))))
    have h₀ (z) : i (m z)+2^(l (m z)-1)+2^(l (m z)-1) ≤ 2^levels (a (v (m z))) := by
      rw [add_assoc,(a₀ z).1]; exact e _
    have l₁ : Entries _ (fun z => R (v (m z)) (l (m z)-1) (i (m z))) :=
      prior m (i:=fun z => i (m z)) (j.pull m) y₀ fun z => (Nat.le_add_right ..).trans (h₀ z)
    have r₁ : Entries _ (fun z => R (v (m z)) (l (m z)-1) (i (m z)+2^(l (m z)-1))) :=
      prior m (i:=fun z => i (m z)+2^(l (m z)-1)) ((j.pull m).add y₁) y₀ h₀
    refine (l₁.mul r₁ (s.pull (v.comp m))).congr ?_
    intro z
    exact (word_add ..).symm.trans (congrArg (word (V (v (m z))) (i (m z))) (a₀ z).1)

theorem Entries.pow {A : ∀ x, Board (n x)} (p : Entries Γ A) (c : Can Γ a) (s : Can Γ n) :
    Entries Γ fun x => (A x)^(a x) := by
  have h : Matrices Γ a (fun x _ => A x) := by
    intro Y Δ v _ _ _
    exact p.pull v
  refine (h.product c s).congr fun x => ?_
  simp [word,List.map_const']

end WilliamsSSE.Paper.Machine
end
