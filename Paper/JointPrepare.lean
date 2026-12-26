import Paper.JointDiagonal

/-! # One left sweep suffices for every choice up to the specified lag -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Joint
open Williams Williams.Components Williams.Action Matrix

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {g : I → ℕ} {h : J → ℕ} {d : K → ℕ} {n m l k : ℕ}
  {A P : Matrix I I ℕ} {B Q : Matrix J J ℕ} {C : Matrix K K ℕ}
  {H U : Matrix I J ℕ} {V Y : Matrix J I ℕ}
  {R : Matrix J K ℕ} {S : Matrix K J ℕ}

theorem allowed_run (a : Filtered g g A) (n : ℕ) (L : Cut.Ops) :
    Allowed g A (Cut.obj n g L A) := by
  induction L generalizing A with
  | nil => exact Allowed.self g A
  | cons x t ih =>
    obtain ⟨s,b⟩ := x
    exact (Cut.allowed s b n a).trans (ih (Cut.preserves a a a))

theorem prepare (a : Filtered g g A) (r : Recurrent A) (m : ℕ) :
    ∃ C, Allowed g A C ∧ Filtered g g C ∧ Recurrent C ∧
      onLevel g g C = onLevel g g A ∧ ∀ k, k ≤ m →
        ∃ D, Strictly g g D ∧ C = onLevel g g A + (onLevel g g A)^k * D := by
  obtain ⟨p,u,t⟩ := uniform_time r
  let q := p*m
  have mq : m ≤ q := Nat.le_mul_of_pos_left m u
  have e : Loops A q := t.1.pad (dvd_mul_right _ _)
  obtain ⟨b,w,_⟩ := width g g
  let L := Cut.lefts b
  let C := Cut.obj q g L A
  have c : Filtered g g C := Cut.filter_obj L a
  have z : onLevel g g C = onLevel g g A := Cut.on_obj L a
  refine ⟨C,allowed_run a q L,c,(recurrent_iff c).mpr ?_,z,?_⟩
  · rw [z,← recurrent_iff a];exact r
  intro k v
  obtain ⟨Y,s,_,h⟩ := Cut.left_factor a a a e e w
  have b : above g g C = (onLevel g g A)^q * Y := h
  refine ⟨(onLevel g g A)^(q-k)*Y,Strictly.left (on_aligned.pow _).filtered s,?_⟩
  rw [← Matrix.mul_assoc,← pow_add,Nat.add_sub_of_le (v.trans mq),← b,← z,on_above]

theorem simultaneous (a : Filtered g g A) (r : Recurrent A) (m : ℕ) :
    ∃ C, Allowed g A C ∧ Filtered g g C ∧ Recurrent C ∧
      onLevel g g C = onLevel g g A ∧
      ∀ {J : Type} [Fintype J] [DecidableEq J] {h : J → ℕ}
        {Q : Matrix J J ℕ} {H : Matrix I J ℕ} {V : Matrix J I ℕ} {n : ℕ},
        n ≤ m → Recurrent Q → Lag (onLevel g g A) Q H V n →
        Aligned h h Q → Aligned g h H → Aligned h g V →
        ∃ B W, Lag C B H W n ∧ Filtered h h B ∧ Recurrent B ∧ Filtered h g W ∧
          onLevel h h B = Q ∧ onLevel h g W = V := by
  obtain ⟨C,t,c,u,e,f⟩ := prepare a r m
  refine ⟨C,t,c,u,e,?_⟩
  intro J _ _ h Q H V n nm rb p b x y
  obtain ⟨D,s,z⟩ := f n nm
  obtain ⟨B,W,l,o,d,w,k⟩ := extend p on_aligned b x y s z
  exact ⟨B,W,l,o,by rw [recurrent_iff o,w];exact rb,d,w,k⟩

end WilliamsSSE.Paper.Joint
