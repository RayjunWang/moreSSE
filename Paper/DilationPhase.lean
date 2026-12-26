import Paper.DilationMove

/-! # The phase seen on an orbit of the coloured cycle -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Dilation
open Williams Williams.StationaryTriangles Matrix Patterns Signed Orders Periods
open scoped Fin.CommRing Fin.NatCast
variable {m n d N k j c : ℕ} [NeZero m] [NeZero d]
open Bridge Williams.PositiveDelay Polynomial
open Decoration Orbits
variable {q p r i : ℕ} [NeZero q]

def red (h : q ∣ d) : Fin d →+ Fin q where
  toFun x := (x.val : Fin q)
  map_zero' := by simp
  map_add' x y := by
    apply Fin.ext
    simp only [Fin.val_natCast,Fin.val_add,Nat.mod_mod_of_dvd _ h,Nat.add_mod_mod,
      Nat.mod_add_mod]

theorem red_cast (h : q ∣ d) (i : ℕ) : red h (i:Fin d) = (i:Fin q) := by
  apply Fin.ext
  change ((↑(i:Fin d) : ℕ) : Fin q).val = _
  rw [Fin.val_natCast,Fin.val_natCast,Fin.val_natCast,Nat.mod_mod_of_dvd _ h]

theorem red_one (h : q ∣ d) : red h 1 = 1 := by simpa using red_cast h 1

theorem red_zero (h : q ∣ d) (a : Fin d) : red h a = 0 ↔ q ∣ a.val :=
  Fin.natCast_eq_zero

theorem phase_at (x : Point d (graph c m)) (i : Fin d) (a : ℕ) :
    (x.val (i+a)).1 = (x.val i).1 + (a:Fin m) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.cast_succ,Nat.cast_succ,← add_assoc,← (follows (x.property (i+a))).1,
      ih,add_assoc]

theorem multiple (x : Point d (graph c m)) : m ∣ d := by
  have h := phase_at x 0 d
  rw [Fin.natCast_self,add_zero] at h
  exact Fin.natCast_eq_zero.mp (add_left_cancel ((add_zero _).trans h) |>.symm)

theorem phase_formula (x : Point d (graph c m)) (i : Fin d) :
    (x.val i).1 = (x.val 0).1 + red (multiple x) i := by
  simpa only [Fin.cast_val_eq_self,zero_add,red,AddMonoidHom.coe_mk,ZeroHom.coe_mk] using
    phase_at x 0 i.val

omit [NeZero d] [NeZero q] in
theorem prime_lcm (pp : Nat.Prime p) (h : p^r ∣ Nat.lcm m i) (b : ¬p^r ∣ m) :
    p^r ∣ i := by
  have u := NeZero.ne m
  by_cases z : i = 0
  · rw [z];exact dvd_zero _
  rw [pp.pow_dvd_iff_le_factorization z]
  rw [pp.pow_dvd_iff_le_factorization u] at b
  rw [pp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero u z),Nat.factorization_lcm u z,
    Finsupp.sup_apply] at h
  exact (le_max_iff.mp h).resolve_left b

end WilliamsSSE.Paper.Dilation
end
