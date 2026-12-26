import Paper.ShortPaths

/-!
# Translation on the finite subsystem and preservation of least periods
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy
open WilliamsSSE.Periods
open WilliamsSSE.Signed (Mat)
open scoped Classical Fin.CommRing Fin.NatCast
open WilliamsSSE.Orbits
variable {m n r N : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat r r}

def translateShort (x : ShortPaths N A) (k : ℕ) : ShortPaths N A :=
  ⟨shift x.val k,by
    obtain ⟨d,p,l,e⟩ := x.property
    exact ⟨d,p,l,by rw [← shift_add,add_comm,shift_add,e]⟩⟩

theorem include_move (i : Fin N) (x : Exact (i.val+1) A) (k : ℕ) :
    includePhase i ((wheel (i.val+1) A).move x k) = translateShort (includePhase i x) k := by
  apply Subtype.ext
  have h := exact_rotation x k
  rw [Int.cast_natCast] at h
  exact h

/-- A bijection of the finite subsystems commuting with one shift. -/
structure ShortMap (N : ℕ) (A : Mat m m) (B : Mat n n) where
  e : ShortPaths N A ≃ ShortPaths N B
  comm : ∀ x, e (translateShort x 1) = translateShort (e x) 1

namespace ShortMap

def back (p : ShortMap N A B) : ShortMap N B A where
  e := p.e.symm
  comm y := by
    apply p.e.injective
    rw [Equiv.apply_symm_apply,p.comm,Equiv.apply_symm_apply]

theorem commute (p : ShortMap N A B) (x : ShortPaths N A) (k : ℕ) :
    p.e (translateShort x k) = translateShort (p.e x) k := by
  induction k with
  | zero =>
    have id₀ {m : ℕ} {A : Mat m m} (z : ShortPaths N A) : translateShort z 0 = z :=
      Subtype.ext (by change shift z.val ↑(0:ℕ) = _; rw [Nat.cast_zero,shift_zero])
    rw [id₀,id₀]
  | succ k ih =>
    have s {m : ℕ} {A : Mat m m} (z : ShortPaths N A) :
        translateShort z (k+1) = translateShort (translateShort z k) 1 :=
      Subtype.ext (by
        change shift z.val ↑(k+1) = shift (shift z.val k) ↑(1 : ℕ)
        rw [Nat.cast_add,shift_add])
    rw [s,p.comm,ih,← s]

theorem returns (p : ShortMap N A B) (x : ShortPaths N A) (d : ℕ) :
    shift (p.e x).val d = (p.e x).val ↔ shift x.val d = x.val := by
  have h {m : ℕ} {A : Mat m m} (z : ShortPaths N A) :
      shift z.val d = z.val ↔ translateShort z d = z :=
    ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩
  rw [h,h,← p.commute,p.e.injective.eq_iff]

theorem least (p : ShortMap N A B) {x : ShortPaths N A} {d : ℕ}
    (h : LeastPeriod x.val d) : LeastPeriod (p.e x).val d :=
  ⟨h.1,(p.returns _ _).mpr h.2.1,fun n u z => h.2.2 n u ((p.returns _ _).mp z)⟩

end ShortMap

end WilliamsSSE.Paper.Conjugacy
end
