import Paper.TimeRemove

/-! # A legal repeated symbol and the next remainder -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
open Williams Williams.Restriction.Truncation Williams.Layer Residues Matrix Finset
variable {N q k : ℕ} {h : 0 < N} {x y z : RingAt N}

def chunk (h : 0 < N) (x y : RingAt N) (i : Fin N) :=
  copies (tau N^i.val) y (residue h x i)

theorem peel_cases (g : Permitted h x y) (i : Fin N) :
    Permitted h (tau N ^ i.val) y ∨ residue h x i = 0 := by
  by_cases e : i.val = 0
  · rcases Permitted.either.mp g with p|p
    · exact Or.inr (residue_vanish i e p)
    · exact Or.inl (Permitted.either.mpr (Or.inr p))
  · exact Or.inl (Permitted.either.mpr
      (Or.inl (by rw [map_pow,aug_zero,zero_pow e])))

theorem chunk_digit (g : Permitted h x y) (i : Fin N) :
    Permitted h (chunk h x y i) y ∧
    digit h (chunk h x y i) y = residue h x i • digit h (tau N^i.val) y := by
  rcases peel_cases g i with p|e
  · exact copies_digit p _
  · simp [chunk,e,copies,Permitted,digit_zero]

theorem High.chunk_sub {i : Fin N} (p : High i.val x) (g : Permitted h x y) :
    High (i.val+1) (x - chunk h x y i) := by
  have r := p.remove h
  unfold chunk
  rcases peel_cases g i with u|u
  · obtain ⟨t,e⟩ := (aug_ideal h _).mp u
    obtain ⟨w,a⟩ := quadratic (tau N^i.val) y (residue h x i)
    rw [a,sub_add_eq_sub_sub]
    apply r.sub
    refine ⟨0,t*w,?_⟩
    rw [mul_zero,zero_add,pow_succ (tau N) i.val,mul_assoc (tau N^i.val) (tau N),← mul_assoc (tau N) t w,← e]
    ring
  · rw [u,copies]
    simpa [u] using r

def peel (h : 0 < N) (x y : RingAt N) (i : Fin N) :=
  inv (chunk h x y i) y * (x - chunk h x y i)

theorem peel_digit (g : Permitted h x y) (i : Fin N) :
    Permitted h (peel h x y i) y ∧ digit h x y - digit h (peel h x y i) y =
      residue h x i • digit h (tau N^i.val) y := by
  obtain ⟨p,e⟩ := chunk_digit g i
  refine ⟨(p.diff g).mul _,?_⟩
  rw [peel,← digit_difference p g,e,sub_sub_cancel]

end WilliamsSSE.Paper.Fast
end
