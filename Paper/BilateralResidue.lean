import Paper.BilateralSignal

/-!
# Integer time and residue classes on a periodic path
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy
open WilliamsSSE.Periods
open WilliamsSSE.Signed (Mat)
open scoped Classical Fin.CommRing Fin.NatCast
variable {m n r d : ℕ} [NeZero d] {A : Mat m m} {B : Mat n n} {C : Mat r r}

theorem cast_zero_iff (k : ℤ) : (k : Fin d) = 0 ↔ (d : ℤ) ∣ k := by
  cases k with
  | ofNat n =>
    change ((n : ℤ) : Fin d) = 0 ↔ (d : ℤ) ∣ (n : ℤ)
    rw [Int.cast_natCast, Fin.natCast_eq_zero, Int.natCast_dvd_natCast]
  | negSucc n =>
    change ((-↑(n+1 : ℕ) : ℤ) : Fin d) = 0 ↔ (d : ℤ) ∣ -↑(n+1 : ℕ)
    rw [Int.cast_neg,neg_eq_zero,dvd_neg,Int.cast_natCast,Fin.natCast_eq_zero,
      Int.natCast_dvd_natCast]

theorem fixed_mul {G : Graph} {x : G.X} {t : ℤ}
    (h : shift x t = x) (z : ℤ) : shift x (t*z) = x := by
  have hn : shift x (-t) = x := by
    calc
      _ = shift (shift x t) (-t) := congrArg (fun y => shift y (-t)) h.symm
      _ = x := by rw [← shift_add,add_neg_cancel,shift_zero]
  induction z using Int.induction_on with
  | zero => rw [mul_zero,shift_zero]
  | succ i ih => rw [mul_add,mul_one,shift_add,ih,h]
  | pred i ih => rw [mul_sub,mul_one,sub_eq_add_neg,shift_add,ih,hn]

theorem same_phase {G : Graph} {x : G.X} (h : shift x d = x)
    {a b : ℤ} (eq : (a : Fin d) = (b : Fin d)) : x.val a = x.val b := by
  have e : (d : ℤ) ∣ a-b := (cast_zero_iff _).mp (by rw [Int.cast_sub,eq,sub_self])
  obtain ⟨z,hz⟩ := e
  have p : shift x (a-b) = x := hz.symm ▸ fixed_mul h z
  have u := congrArg (fun y : G.X => y.val b) p
  change x.val (a-b+b) = x.val b at u
  rwa [sub_add_cancel] at u

theorem observed_residue {x : (edgeGraph A).X} (h : shift x d = x) (k : ℤ) :
    observed x (k : Fin d).val = observed x k :=
  congrArg (fun e : Arcs A => (e.1,e.2.2.val))
    (same_phase h (a := ↑(k : Fin d).val) (b := k)
      (by rw [Int.cast_natCast,Fin.cast_val_eq_self]))

end WilliamsSSE.Paper.Conjugacy
end
