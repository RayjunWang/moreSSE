import Paper.CollectBucket

/-! # Word congruence and the root relations inside the search -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.CentralWord
open Williams Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation

variable {N i j k l : ℕ} {u v x y : Script}

theorem Derived.refl (N : ℕ) (u : Script) : Derived N u u :=
  from_inputs u 0 0 0 0 nilTerms nilTerms (by simp [inputs])

theorem Derived.symm (h : Derived N u v) : Derived N v u :=
  from_combine (c := (v,u)) h h (by simp [combine])

theorem Derived.trans (h : Derived N u v) (g : Derived N v x) : Derived N u x :=
  from_combine (c := (u,x)) h g (by simp [combine, guard])

theorem Derived.product (h : Derived N u v) (g : Derived N x y) :
    Derived N (u ++ x) (v ++ y) :=
  from_combine (c := (u ++ x,v ++ y)) h g (by simp [combine])

theorem derive_diag (N i : ℕ) (a : Terms) : Derived N (letter i i a) [] :=
  from_inputs [] i 0 0 0 a nilTerms (by simp [inputs])

theorem derive_zero (N i j : ℕ) : Derived N (letter i j nilTerms) [] :=
  from_inputs [] i j 0 0 nilTerms nilTerms (by simp [inputs])

theorem derive_equal (i j : ℕ) {a b : Terms} (h : value N a = value N b) :
    Derived N (letter i j a) (letter i j b) := by
  have e := (value_eq N a b).mp h
  exact from_inputs [] i j 0 0 a b (by simp [inputs,guard,e])

theorem derive_add (N : ℕ) (a b : Terms) (h : i ≠ j) :
    Derived N (letter i j (plus a b)) (letter i j a ++ letter i j b) :=
  from_inputs [] i j 0 0 a b (by simp [inputs,guard,h])

theorem derive_apart (N : ℕ) (a b : Terms) (ij : i ≠ j) (kl : k ≠ l)
    (il : i ≠ l) (jk : j ≠ k) :
    Derived N (letter i j a ++ letter k l b) (letter k l b ++ letter i j a) :=
  from_inputs [] i j k l a b (by simp [inputs,guard,ij,kl,il,jk])

theorem derive_chain (N : ℕ) (a b : Terms) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
    Derived N (letter i j a ++ letter j k b)
      (letter i k (times a b) ++ (letter j k b ++ letter i j a)) :=
  from_inputs [] i j k 0 a b (by simp [inputs,guard,ij,jk,ik])

end WilliamsSSE.Paper.CentralWord
end
