import Paper.FrameAction

/-! # Telescoping a bounded graph path into small automorphisms and a final map -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Frames
open Matrix WilliamsSSE.Paper.Pivot
variable {I : Type} {m n r t : ℕ}
variable {Y : Z m n} {K : Z n n} {δ : ℤ}
variable {R : Type} [CommRing R] {s : ℕ}
variable {X Y' D : Fin s → Z r r} {P Q : Mat r} {u v : (Mat r)ˣ} {a b : ℕ}

inductive Through (t : ℕ) :
    ℕ → (Fin s → Z r r) → (Fin s → Z r r) → (Mat r)ˣ → Prop where
  | idle {X : Fin s → Z r r} (h : ∀ i, Small t (X i)) : Through t 0 X X 1
  | step {X Y D : Fin s → Z r r} {u v : (Mat r)ˣ} {m : ℕ}
      (h : ∀ i, Small t (X i)) (p : Acts X Y u) (b : Size t u) (g : Through t m Y D v) :
      Through t (m+1) X D (u*v)

theorem same (X : Fin s → Z r r) : Acts X X 1 := fun _ => by
  rw [Units.val_one,Matrix.mul_one,Matrix.one_mul]

theorem Through.ends (e : Through t m X Y' u) :
    (∀ i, Small t (X i)) ∧ (∀ i, Small t (Y' i)) ∧ Acts X Y' u := by
  induction e with
  | idle h => exact ⟨h,h,same _⟩
  | step h p _ _ ih => exact ⟨h,ih.2.1,p.mul ih.2.2⟩

def localBits (s r t : ℕ) := r+(r+(budget s r t+t)+budget s r t)

theorem Through.split (e : Through t m X Y' u) :
    ∃ (v : (Mat r)ˣ) (l : List (Mat r)ˣ), Acts X Y' v ∧ Size (budget s r t) v ∧
      l.length=m ∧ (∀ w ∈ l, Acts Y' Y' w ∧ Size (localBits s r t) w) ∧
      v*l.prod=u := by
  induction e with
  | idle h => exact ⟨1,[],same _,(id_size _).mono (Nat.zero_le _),rfl,by simp,by simp⟩
  | @step X Y D u v m h p b g ih =>
    obtain ⟨a,l,q,z,d,w,rfl⟩ := ih
    obtain ⟨c,i,j⟩ := exists_small h g.ends.2.1 (p.mul q)
    refine ⟨c,c⁻¹*u*a :: l,i,j,by simp [d],?_,?_⟩
    · intro x e
      rcases List.mem_cons.mp e with rfl|y
      · exact ⟨(i.inv.mul p).mul q,(j.inv.mul b).mul z⟩
      exact w x y
    rw [List.prod_cons]
    simp [mul_assoc]

end WilliamsSSE.Paper.Frames
end
