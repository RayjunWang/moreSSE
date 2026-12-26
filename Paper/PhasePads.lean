import SSE

/-! # Adding lengths of closed walks at the two endpoints -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PhaseOrder
open Matrix Williams Williams.Components
variable {I : Type} [Fintype I] [DecidableEq I]
  {A : Matrix I I ℕ} {x y : I} {n m d L p q g : ℕ}

/-- A length that can be added by closed walks at the two endpoints. -/
def Pad (A : Matrix I I ℕ) (x y : I) (n : ℕ) :=
  ∃ i j, i+j=n ∧ (A^i) x x ≠ 0 ∧ (A^j) y y ≠ 0

theorem Pad.zero (A : Matrix I I ℕ) (x y : I) : Pad A x y 0 :=
  ⟨0,0,rfl,by simp,by simp⟩

theorem Pad.add (u : Pad A x y m) (v : Pad A x y n) : Pad A x y (m+n) := by
  obtain ⟨a,b,rfl,c,e⟩ := u
  obtain ⟨i,j,rfl,h,k⟩ := v
  exact ⟨a+i,b+j,by omega,path_join c h,path_join e k⟩

theorem Pad.multiple (u : Pad A x y m) (i : ℕ) : Pad A x y (i*m) := by
  induction i with
  | zero => rw [zero_mul]; exact Pad.zero ..
  | succ i ih => rw [Nat.succ_mul];exact ih.add u

theorem Pad.apply (h : Pad A x y m) (a : (A^n) x y ≠ 0) :
    (A^(n+m)) x y ≠ 0 := by
  obtain ⟨i,j,rfl,u,v⟩ := h
  rw [show n+(i+j)=i+n+j by omega]
  exact path_join (path_join u a) v

def Difference (A : Matrix I I ℕ) (x y : I) (p : ℕ) :=
  ∃ a, Pad A x y a ∧ Pad A x y (a+p)

theorem Difference.first (h : Gap A x p) (y : I) : Difference A x y p := by
  obtain ⟨a,u,v⟩ := h
  exact ⟨a,⟨a,0,rfl,u,by simp⟩,⟨a+p,0,rfl,v,by simp⟩⟩

theorem Difference.last (x : I) (h : Gap A y q) : Difference A x y q := by
  obtain ⟨a,u,v⟩ := h
  exact ⟨a,⟨0,a,zero_add _,by simp,u⟩,⟨0,a+q,zero_add _,by simp,v⟩⟩

theorem Difference.sub (h : Difference A x y p) (v : Difference A x y q) (e : q≤p) :
    Difference A x y (p-q) := by
  obtain ⟨a,b,c⟩ := h
  obtain ⟨d,u,w⟩ := v
  refine ⟨a+(d+q),b.add w,?_⟩
  rw [show a+(d+q)+(p-q)=a+p+d by omega]
  exact c.add u

end WilliamsSSE.Paper.PhaseOrder
end
