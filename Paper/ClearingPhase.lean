import Paper.ClearingColor

/-! # Perron signs on all matched phases -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Clearing
open Williams.PositiveDelay Williams.Components Matrix
variable {I J P : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {A : Matrix I I ℕ} {B : Matrix J J ℕ} {U : Matrix I J ℕ} {V : Matrix J I ℕ}
  {C : Matrix I I ℤ} {D : Matrix J J ℤ} {Z : Matrix I J ℤ} {Y : Matrix J I ℤ}
  {q k n m a b d : ℕ}
variable [PartialOrder P] [DecidableEq P] {r : I → P} {s : J → P}

def PhaseSigns (r : I → P) (s : J → P) (C : Matrix I I ℤ) (D : Matrix J J ℤ)
    (Z : Matrix I J ℤ) : Prop :=
  ∀ p, ∃ c : ℝ, 0 < c ∧ Multiplier (part r r p C) (part s s p D) (part r s p Z) c

theorem phase (u : Linear.Frame A r q) (v : Linear.Frame B s q)
    (g : Linear.Pair A B r s q Z Y k) :
    PhaseSigns r s (ints A^q) (ints B^q) Z ↔ AllPlus r s (ints A^q) Z := by
  apply forall_congr'
  intro p
  let _ := part_nonempty u.onto p
  let _ := part_nonempty v.onto p
  exact (color (u.fills.part_bright p) (v.fills.part_bright p)
    (g.raised.restrict u.fills.supp v.fills.supp g.along g.across p)).symm

/-- The matrices realizing the two independently chosen clearings are
the exact nonnegative representatives, with lag increased by both delays. -/
def Realized (A : Matrix I I ℕ) (B : Matrix J J ℕ) (Z : Matrix I J ℤ)
    (Y : Matrix J I ℤ) (m a b : ℕ) : Prop :=
  ∃ U V, ints U = ints A^a * Z ∧ ints V = ints B^b * Y ∧ Lag A B U V (a+b+m)

theorem lag_equations :
    Signed (ints A) (ints B) (ints U) (ints V) m ↔ Lag A B U V m := by
  constructor
  · intro h
    refine ⟨ints_inj ?_,ints_inj ?_,ints_inj ?_,ints_inj ?_⟩
    · rw [ints_mul,ints_mul,h.forward]
    · rw [ints_mul,ints_mul,h.reverse]
    · rw [ints_mul,ints_pow,h.first]
    · rw [ints_mul,ints_pow,h.second]
  · intro h
    refine ⟨?_,?_,?_,?_⟩
    · rw [← ints_mul,← ints_mul,h.left]
    · rw [← ints_mul,← ints_mul,h.right]
    · rw [← ints_mul,← ints_pow,h.first]
    · rw [← ints_mul,← ints_pow,h.last]

theorem realize (g : Signed (ints A) (ints B) Z Y m)
    (u : Good (ints A^a*Z)) (v : Good (ints B^b*Y)) :
    Realized A B Z Y m a b := by
  refine ⟨_,_,ints_nat u,ints_nat v,lag_equations.mp ?_⟩
  rw [ints_nat u,ints_nat v]
  exact g.delay a b

theorem positive_of_realized (u : Linear.Frame A r q) (v : Linear.Frame B s q)
    (g : Linear.Pair A B r s q Z Y k) (hq : 0 < q)
    (h : Realized A B Z Y (q*k) a b) :
    PhaseSigns r s (ints A^q) (ints B^q) Z := by
  obtain ⟨U,V,e,_,_⟩ := h
  apply (phase u v g).mpr
  apply one_step_converse hq (Nat.add_zero (q*k)) g.lag (good_ints A)
    u.onto v.onto u.fills v.fills g.along (by simpa only [pow_zero,Matrix.one_mul] using g.across)
    (n := a)
  rw [← e]
  exact good_ints U

end WilliamsSSE.Paper.Clearing
end
