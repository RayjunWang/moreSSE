import Paper.ClearingPerron

/-! # Existence of the two nonzero real multipliers -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Clearing
open Williams.PositiveDelay Williams.Components Matrix
variable {I J P : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {A : Matrix I I ℕ} {B : Matrix J J ℕ} {U : Matrix I J ℕ} {V : Matrix J I ℕ}
  {C : Matrix I I ℤ} {D : Matrix J J ℤ} {Z : Matrix I J ℤ} {Y : Matrix J I ℤ}
  {q k n m a b d : ℕ}

open Oscillation

/-- The factor is measured between positive Perron rows with sum one. -/
def Multiplier (C : Matrix I I ℤ) (D : Matrix J J ℤ) (Z : Matrix I J ℤ)
    (c : ℝ) : Prop :=
  ∃ r x y, Weight (Oscillation.cast C) x r ∧ Weight (Oscillation.cast D) y r ∧
    x ᵥ* Oscillation.cast Z = c • y

variable [Nonempty I] [Nonempty J]

theorem multipliers (p : Bright C) (l : Bright D) (v : Signed C D Z Y k) :
    ∃ t x y u w, Weight (Oscillation.cast C) x t ∧ Weight (Oscillation.cast D) y t ∧
      x ᵥ* Oscillation.cast Z = u • y ∧ y ᵥ* Oscillation.cast Y = w • x ∧
      u*w = t^k ∧ 0 < u*w := by
  obtain ⟨t,x,h⟩ := baseRow p
  obtain ⟨s,y,g⟩ := baseRow l
  have a := positive p
  have b := positive l
  have u : 0 < t := zero_lt_one.trans_le h.rate
  obtain ⟨e,c,d,ec,ed,r⟩ := common (l := k) (q := 1) (R := Oscillation.cast Z) (S := Oscillation.cast Y)
    (fun i j => (a i j).le) (fun i j => (b i j).le)
    h.mul g.mul h.pos g.pos u (zero_lt_one.trans_le g.rate)
    (by rw [← cast_mul,v.forward,cast_mul])
    (by rw [← cast_mul,v.reverse,cast_mul])
    (by rw [← cast_mul,v.first,cast_power])
    (by rw [← cast_mul,v.second,cast_power])
    (by rwa [pow_one]) (by rwa [pow_one])
  subst s
  exact ⟨t,x,y,c,d,h,g,ec,ed,r,r.symm ▸ pow_pos u k⟩

theorem color (p : Bright C) (l : Bright D) (v : Signed C D Z Y k) :
    Plus C Z ↔ ∃ c : ℝ, 0 < c ∧ Multiplier C D Z c := by
  constructor
  · intro a
    obtain ⟨t,x,y,u,w,h,g,f,_⟩ := multipliers p l v
    exact ⟨u,(plus_iff p l v h g.pos f).mp a,t,x,y,h,g,f⟩
  · rintro ⟨u,a,t,x,y,h,g,f⟩
    exact (plus_iff p l v h g.pos f).mpr a

end WilliamsSSE.Paper.Clearing
end
