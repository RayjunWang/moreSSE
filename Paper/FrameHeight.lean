import Paper.FrameSmall

/-! # Rational matrix products with explicit common denominators -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Frames
open Matrix WilliamsSSE.Paper.Pivot
variable {I : Type} {m n r t : ℕ}
variable {Y : Z m n} {K : Z n n} {δ : ℤ}
variable {R : Type} [CommRing R] {s : ℕ}
variable {X Y' D : Fin s → Z r r} {P Q : Mat r} {u v : (Mat r)ˣ} {a b : ℕ}

def Low (a : ℕ) (P : Mat r) :=
  ∃ (F : Z r r) (d : ℤ), d ≠ 0 ∧ Small a F ∧ d.natAbs ≤ 2^a ∧ lift F = (d:ℚ) • P

def Size (a : ℕ) (u : (Mat r)ˣ) := Low a (u:Mat r) ∧ Low a (↑u⁻¹:Mat r)

theorem Low.mono (h : Low a P) (q : a ≤ b) : Low b P := by
  obtain ⟨F,d,n,l,w,e⟩ := h
  exact ⟨_,_,n,l.weaken q,w.trans (Nat.pow_le_pow_right (by decide) q),e⟩

theorem integral_low {F : Z r r} (l : Small t F) : Low t (lift F) :=
  ⟨F,1,by decide,l,Nat.one_le_pow _ _ (by decide),by simp⟩

theorem Low.mul (h : Low a P) (k : Low b Q) : Low (r+(a+b)) (P*Q) := by
  obtain ⟨F,c,u,l,w,e⟩ := h
  obtain ⟨G,d,v,p,q,i⟩ := k
  refine ⟨F*G,c*d,mul_ne_zero u v,l.mul p,?_,?_⟩
  · rw [Int.natAbs_mul]
    exact (Nat.mul_le_mul w q).trans (by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..))
  rw [lift_mul,e,i,Matrix.smul_mul,Matrix.mul_smul,Int.cast_mul,mul_smul]

theorem Size.mono (h : Size a u) (q : a ≤ b) : Size b u :=
  ⟨h.1.mono q,h.2.mono q⟩

theorem Size.inv (h : Size a u) : Size a u⁻¹ :=
  ⟨h.2,by rw [inv_inv];exact h.1⟩

theorem Size.mul (h : Size a u) (k : Size b v) : Size (r+(a+b)) (u*v) := by
  refine ⟨h.1.mul k.1,?_⟩
  rw [_root_.mul_inv_rev,add_comm a b]
  exact k.2.mul h.2

theorem id_size (r : ℕ) : Size 0 (1 : (Mat r)ˣ) := by
  have u := integral_low (unit r)
  rw [lift_one] at u
  exact ⟨u,by rw [inv_one];exact u⟩

theorem product_size (l : List (Mat r)ˣ) (h : ∀ u ∈ l, Size a u) :
    Size ((r+a)*l.length) l.prod := by
  induction l with
  | nil => simpa using id_size r
  | cons v l ih =>
    have w := (h v List.mem_cons_self).mul (ih fun u e => h u (List.mem_cons_of_mem _ e))
    rw [List.prod_cons,List.length_cons,Nat.mul_succ]
    exact w.mono (by omega)

end WilliamsSSE.Paper.Frames
end
