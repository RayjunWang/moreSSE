import Paper.ReadableHalves

/-! # Access to all bits of a product -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
variable {i j : X → ℕ} {S : X → Prop} {u : X → ℕ → ℕ}
open Finset

theorem Stream.product (p : Can Γ a) (h : Stream Γ a u) :
    Read Γ fun x => ∏ j ∈ range (a x), u x j := by
  obtain ⟨b,c,t⟩ := h.limit p
  let V (x : X) := ones (a x) (u x)
  let D (x : X) (l k : ℕ) := k+2^l ≤ 2^levels (a x)
  have r : ∀ x j, V x j ≤ 2^b x := by
    intro x j
    unfold V ones
    split
    next e => exact (t x j e).le
    next e => exact Nat.one_le_pow _ _ (by decide)
  apply Read.congr (f:=fun x => chunk (V x) (levels (a x)) 0)
    _ (fun _ => padded ..)
  refine Read.table (u:=fun x => chunk (V x)) (D:=D) p.levels p.upper.bound
    (p.upper.add (.lit 1)) ((c.mul p.upper).add (.lit 1)) (.lit 0)
    (fun x => (zero_add _).le) (fun x l i s b₁ => ?_) ?_
  · exact ⟨Nat.lt_succ_of_le ((Nat.le_add_right ..).trans b₁),chunk_limit s (r x)⟩
  intro Y Δ v l i y j d e prior
  apply y.zero.read_branch
  · let m := Query.incl Δ fun z => l z=0
    refine (Stream.pad (u:=fun z => u (v (m z))) (h.pull (v.comp m))
      (p.pull (v.comp m)) (j.pull m)).congr ?_
    intro z
    change V (v z) (i z) = chunk (V (v z)) (l z) (i z)
    rw [z.property,chunk_zero]
  · let m := Query.incl Δ fun z => l z≠0
    have y₀ (z) : 0<l (m z) := Nat.pos_of_ne_zero z.property
    have a₀ (z) := levels_step (y₀ z) (d (m z))
    have q := (p.upper.pull (v.comp m)).bound
    have y₁ := (Can.lit 2).pow ((y.pull m).sub (.lit 1))
      (q.mono fun z => Nat.pow_le_pow_right (by decide)
        ((Nat.sub_le _ _).trans (d (m z))))
    have h₀ (z) : i (m z)+2^(l (m z)-1)+2^(l (m z)-1) ≤ 2^levels (a (v (m z))) := by
      rw [add_assoc,(a₀ z).1]
      exact e _
    have s := prior m (j.pull m) y₀ fun z => (Nat.le_add_right ..).trans (h₀ z)
    have b₁ := prior m ((j.pull m).add y₁) y₀ h₀
    apply (s.mul b₁).congr
    intro z
    exact (chunk_next ..).symm.trans
      (congrArg (fun t => chunk (V (v (m z))) t (i (m z))) (Nat.sub_add_cancel (y₀ z)))

theorem Read.pow (p : Read Γ f) (q : Can Γ a) : Read Γ (fun x => f x^a x) := by
  have h : Stream Γ a (fun x _ => f x) := by
    intro Y Δ v _ _ _
    exact p.pull v
  exact (h.product q).congr fun _ => by simp

end WilliamsSSE.Paper.Machine
end
