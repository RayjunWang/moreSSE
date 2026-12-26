import Paper.TimeGeometric

/-! # Binary powering in the deformed addition law -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Williams.Restriction.Truncation Williams.Layer Residues Matrix Finset
variable {m l k : X → ℕ} {u w t : ∀ x, RingAt (n x)} {h : ∀ x, 0 < n x}
  {i : ∀ x, Fin (n x)} {P : X → Prop} {z : X → ℤ}

theorem copies_add {N : ℕ} (x y : RingAt N) (r s : ℕ) :
    copies x y (r+s) = Symbols.plus y (copies x y r) (copies x y s) := by
  induction s with
  | zero => simp [copies,Symbols.plus]
  | succ s ih =>
    rw [Nat.add_succ,copies.eq_2,copies.eq_2,ih]
    simp only [Symbols.plus]
    ring

def leadingBits (a l : ℕ) := a / 2^(a.size-l)

theorem bits_half {a l : ℕ} (e : l<a.size) :
    leadingBits a (l+1) / 2 = leadingBits a l := by
  unfold leadingBits
  rw [Nat.div_div_eq_div_mul,← pow_succ,show a.size-(l+1)+1=a.size-l by omega]

theorem copies_step {N a l : ℕ} (x y : RingAt N) (e : l<a.size) :
    let b := copies x y (leadingBits a l)
    let c := Symbols.plus y b b
    copies x y (leadingBits a (l+1)) =
      if leadingBits a (l+1) % 2 = 0 then c else Symbols.plus y c x := by
  dsimp only
  have d := bits_half e
  rw [← copies_add]
  split
  · congr 1; omega
  · rw [← copies];congr 1;omega

theorem Can.leadingBits (p : Can Γ a) (q : Can Γ l) :
    Can Γ fun x => Fast.leadingBits (a x) (l x) :=
  p.div ((Can.lit 2).power (p.sizeBrief.sub q))

theorem Series.copies (p : Series Γ u) (q : Series Γ w) (d : Brief Γ n) (r : Can Γ a) :
    Series Γ fun x => copies (u x) (w x) (a x) := by
  have b : Series Γ fun x =>
      Residues.copies (u x) (w x) (leadingBits (a x) (a x).size) := by
    refine Series.iterate (c:=fun x j => Residues.copies (u x) (w x) (leadingBits (a x) j))
      d r.sizeBrief (zero.congr fun _ => ?_) ?_
    · simp [leadingBits,Nat.div_eq_of_lt (Nat.lt_size_self _),Residues.copies]
    intro Y Δ v l f e t
    have z := d.pull v
    have c := t.plus t (q.pull v) z
    have h := ((r.pull v).leadingBits (f.can.add (.lit 1))).mod (.lit 2)
    exact (Series.choose h.zero c (c.plus (p.pull v) (q.pull v) z)).congr
      fun y => (copies_step _ _ (e y)).symm
  exact b.congr fun _ => by simp [leadingBits]

end WilliamsSSE.Paper.Fast
end
