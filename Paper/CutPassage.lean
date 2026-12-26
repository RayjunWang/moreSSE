import Paper.OrientationPrice

/-! # Every sufficiently long path meets a home vertex -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ConnectedCut
open Williams Williams.Components Williams.Subdivision Matrix
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {F : ℕ → Matrix I I ℕ} {e : Expansion F} {m n k p : ℕ}
  {B : Matrix J J ℕ} {U : Matrix (I ⊕ e.R) J ℕ} {V : Matrix J (I ⊕ e.R) ℕ}

theorem right_path {a b : e.R} (h : (e.N ^ n) a b ≠ 0) :
    (e.graph ^ n) (.inr a) (.inr b) ≠ 0 := by
  induction n generalizing a b with
  | zero => simpa [one_apply] using h
  | succ n ih =>
    rw [pow_succ] at h ⊢
    obtain ⟨x,u,v⟩ := via_rect h
    exact through (ih u) (show e.graph (.inr x) (.inr b) ≠ 0 from v)

theorem pulse {i j : I} (e : Expansion F) (t : F n i j ≠ 0) :
    (e.graph ^ (n+1)) (.inl i) (.inl j) ≠ 0 := by
  cases n with
  | zero => rw [pow_one]; exact t
  | succ n =>
    rw [e.coeff] at t
    obtain ⟨b,h,r⟩ := via_rect t
    obtain ⟨a,s,d⟩ := via_rect h
    rw [pow_succ,pow_succ']
    exact through (through (show e.graph (.inl i) (.inr a) ≠ 0 from s) (right_path d))
      (show e.graph (.inr b) (.inl j) ≠ 0 from r)

def Pass (e : Expansion F) (u v : I ⊕ e.R) : Prop :=
  ∃ (i : I) (r s : ℕ), (e.graph^r) u (.inl i) ≠ 0 ∧ (e.graph^s) (.inl i) v ≠ 0

theorem pass_or {u v : I ⊕ e.R} (h : (e.graph^n) u v ≠ 0) :
    Pass e u v ∨ ∃ a b, u = .inr a ∧ v = .inr b ∧ (e.N^n) a b ≠ 0 := by
  induction n generalizing u v with
  | zero =>
    have eq : u = v := by by_contra ne; simp [ne] at h
    subst v
    cases u with
    | inl i => exact Or.inl ⟨i,0,0,h,h⟩
    | inr a => exact Or.inr ⟨a,a,rfl,rfl,by simp⟩
  | succ n ih =>
    cases v with
    | inl j => exact Or.inl ⟨j,n+1,0,h,by simp⟩
    | inr b =>
      rw [pow_succ] at h
      obtain ⟨w,r,t⟩ := via_rect h
      rcases ih r with ⟨i,d,l,p,q⟩|⟨a,c,rfl,rfl,v⟩
      · exact Or.inl ⟨i,d,l+1,p,by rw [pow_succ]; exact through q t⟩
      exact Or.inr ⟨a,b,rfl,rfl,by rw [pow_succ]; exact through v t⟩

theorem visit (r : Lag e.graph B U V k) (hb : Recurrent B) (x : J) :
    ∃ (i : I) (s t : ℕ), (V * e.graph^s) x (.inl i) ≠ 0 ∧
      (e.graph^t * U) (.inl i) x ≠ 0 := by
  obtain ⟨q,nil⟩ := e.nil
  obtain ⟨d,hd,z⟩ := hb x
  have l := Nat.le_mul_of_pos_left (q+k) hd
  obtain ⟨a,w⟩ := Nat.exists_eq_add_of_le l
  have b := loop_repeat z (q+k)
  rw [w,add_right_comm,← r.round] at b
  obtain ⟨u,p,t⟩ := via_rect b
  obtain ⟨v,h,c⟩ := via_rect t
  rcases pass_or h with ⟨i,s,t,g,y⟩|⟨i,j,_,_,m⟩
  · exact ⟨i,s,t,through p g,through y c⟩
  rw [pow_add,nil,Matrix.zero_mul,Matrix.zero_apply] at m
  exact (m rfl).elim

end WilliamsSSE.Paper.ConnectedCut
end
