import Paper.AffinePrimitive

/-! # A primitive return fixes the period independently of its starting phase -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.AffineLabels
open Williams Williams.Components Matrix Stationary _root_.WilliamsSSE.Paper.Joint
open WilliamsSSE.Signed (Mat)
variable {I J D : Type} [Fintype I] [Fintype J] [Fintype D]
    [DecidableEq I] [DecidableEq J] [DecidableEq D] {m n p k d q N K i j : ℕ}
    {A : Matrix I I ℕ} {B : Matrix J J ℕ} {C : Matrix D D ℕ}
    {U : Matrix I J ℕ} {V : Matrix J I ℕ} {R : Matrix J D ℕ} {S : Matrix D J ℕ}
    {g : I → ℕ} {h : J → ℕ}

theorem consecutive (c : Phases g A p) (a : PrimitiveGraph (returnAt g A p)) :
    ∃ o, Gap A o p := by
  obtain ⟨⟨x⟩,k,hk,h⟩ := a
  have e : ∃ z, returnAt g A p z x ≠ 0 := by
    have u := h x x
    cases k with
    | zero => omega
    | succ k =>
      rw [pow_succ] at u
      obtain ⟨z,_,e⟩ := via_rect u
      exact ⟨z,e⟩
  obtain ⟨z,hz⟩ := e
  have q : (returnAt g A p^(k+1)) x x ≠ 0 := by
    rw [pow_succ]; exact through (h x z) hz
  have lift (n : ℕ) (e : (returnAt g A p^n) x x ≠ 0) : (A^(p*n)) x.val x.val ≠ 0 := by
    unfold returnAt at e
    rw [← own_pow c.returns.filtered,← pow_mul] at e
    exact e
  exact ⟨x.val,p*k,lift _ (h x x),by rw [← Nat.mul_succ];exact lift _ q⟩

theorem gap_dvd {o : I} (c : Phases g A p) (a : Gap A o q) : p ∣ q := by
  obtain ⟨n,l,r⟩ := a
  apply Nat.modEq_zero_iff_dvd.mp
  apply Nat.ModEq.add_left_cancel' (g o+n)
  rw [Nat.add_zero,Nat.add_assoc]
  exact (c.walk r).symm.trans (c.walk l)

theorem common_period {u : I → ℕ} (c : Phases g A p) (a : PrimitiveGraph (returnAt g A p))
    (b : Phases u A q) (t : PrimitiveGraph (returnAt u A q)) : p=q := by
  obtain ⟨_,l⟩ := consecutive c a
  obtain ⟨_,r⟩ := consecutive b t
  exact Nat.dvd_antisymm (gap_dvd c r) (gap_dvd b l)

theorem align_phase {u : I → ℕ} (c : Phases g A p) (b : Phases u A p)
    (a : Communicates A) (t : PrimitiveGraph (returnAt u A p)) :
    ∃ d : ℕ, Aligned g u (A^d) := by
  obtain ⟨⟨o,z⟩⟩ := t.1
  refine ⟨g o,fun x y e => ?_⟩
  obtain ⟨l,h⟩ := a o x
  rw [c.walk h,b.walk (path_join h e),z,zero_add,Nat.add_comm]

end WilliamsSSE.Paper.AffineLabels
end
