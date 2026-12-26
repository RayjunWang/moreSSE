import Paper.RenewalAction

/-! # The positive subsemiring of a marked cyclic presentation -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Renewal
open Williams WilliamsSSE.Bridge Polynomial Finset
variable {h k m d i : ℕ} {p : ℕ → ℕ} {f : Z}
open Williams.PositiveDelay Matrix
open WilliamsSSE.Signed (Mat)
variable {u v : Space f} {g : Fin m → Space f} {A U V : Mat m m} {a b : ℕ}


theorem trivial (a : ℕ) : Runs A g (red f X ^ a) a 1 := by
  refine ⟨by simp,?_⟩
  have e : cm (ints (1 : Mat m m)) = 1 := by
    ext i j
    by_cases x : i = j <;> simp [cm,ints_apply,Matrix.one_apply,x]
  rw [e,cols_id]
  funext i
  rw [Pi.smul_apply,Function.comp_apply,times_apply,reduce_smul,map_pow]

def cone (s : Model (turn (ints A)) g) : Subsemiring (Space f) where
  carrier := {u | ∃ a U, Runs A g u a U}
  zero_mem' := by
    refine ⟨0,0,by simp,?_⟩
    ext i
    simp [Marks.cols,Marks.ev,cm,ints_apply,times_apply]
  one_mem' := ⟨0,1,by simpa only [pow_zero] using (trivial (A:=A) (g:=g) 0)⟩
  add_mem' := by
    rintro u v ⟨a,U,h⟩ ⟨b,V,y⟩
    have w := y.raise s a
    rw [add_comm b] at w
    exact ⟨_,_,(h.raise s b).add w⟩
  mul_mem' := by
    rintro u v ⟨a,U,h⟩ ⟨b,V,y⟩
    exact ⟨_,_,h.mul y⟩

theorem variable_mem (s : Model (turn (ints A)) g) : red f X ∈ cone s :=
  ⟨1,1,by simpa only [pow_one] using (trivial (A:=A) (g:=g) 1)⟩

theorem natural_mem {R : Type} [CommRing R] (S : Subsemiring R) (n : ℕ) : (n : R) ∈ S := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact S.zero_mem
  | succ n ih => rw [Nat.cast_succ]; exact S.add_mem ih S.one_mem

theorem from_coeff {S : Subsemiring (Space f)} (x : red f X ∈ S) (a : Z)
    (e : ∀ i, 0 ≤ a.coeff i) : red f a ∈ S := by
  rw [a.as_sum_range_C_mul_X_pow,map_sum]
  apply S.sum_mem
  intro i _
  rw [map_mul,map_pow]
  apply S.mul_mem _ (S.pow_mem x i)
  have v : C (a.coeff i) = ((a.coeff i).toNat : Z) := by
    rw [← map_natCast (C : ℤ →+* Z),Int.toNat_of_nonneg (e i)]
  rw [v,map_natCast]
  exact natural_mem S _

end WilliamsSSE.Paper.Renewal
end
