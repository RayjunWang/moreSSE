import Paper.RegisterNumerator

/-! # Lengths and endpoints of the computed labels -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
open Address (Label Node tuple matrix)
open Forms (rational)
variable {s n N d : ℕ} {w : Option (Fin s) → ℤ} {u v : Node s n N}
open Address (vertices)
open Routes

theorem via_end (r : Relation.ReflTransGen (localStep w d n N) u v) :
    via w d u v (vertices s n N) = v := by
  apply position_end
  exact (Search.finite _ (by rw [Fintype.card_fin];exact Nat.le_succ _)).mp r

theorem via_step (r : Relation.ReflTransGen (localStep w d n N) u v)
    {k : ℕ} (h : k<vertices s n N) :
    Search.Next (localStep w d n N) (via w d u v k) (via w d u v (k+1)) :=
  (position_next _ _ _ _ ((Search.finite _
    (by rw [Fintype.card_fin];exact Nat.le_succ _)).mp r) h).1

theorem walk_part (p : 0<d) (r : Relation.ReflTransGen (localStep w d n N) u v)
    {k : ℕ} (t : k≤vertices s n N) :
    ∃ l ≤ k, Walk (Local.links w d n N) l (tuple u) (tuple (via w d u v k))
      (outward w d u v k) (inward w d u v k) := by
  induction k with
  | zero =>
    simp only [outward,inward,Local.divide,reverseWord,pow_zero,word_zero,
      Nat.cast_one,inv_one,one_smul,map_one]
    exact ⟨0,le_rfl,.idle _⟩
  | succ k ih =>
    obtain ⟨l,h,a⟩ := ih (by omega)
    obtain ⟨m,e,b⟩ := hop p (via_step r t)
    rw [outward_succ,inward_succ]
    exact ⟨l+m,Nat.add_le_add h e,a.join b⟩

def outLabel (w : Option (Fin s) → ℤ) (d : ℕ) (u v : Node s n N) :=
  outward w d u v (vertices s n N)
def inLabel (w : Option (Fin s) → ℤ) (d : ℕ) (u v : Node s n N) :=
  inward w d u v (vertices s n N)

theorem rooted_walk (p : 0<d) (r : Relation.ReflTransGen (localStep w d n N) u v) :
    ∃ k ≤ vertices s n N, Walk (Local.links w d n N) k (tuple u) (tuple v)
      (outLabel w d u v) (inLabel w d u v) := by
  have h := walk_part p r le_rfl
  rw [via_end r] at h
  exact h

theorem via_self (p : 0<d) (u : Node s n N) (w : Option (Fin s) → ℤ) :
    outLabel w d u u=1 ∧ inLabel w d u u=1 := by
  unfold outLabel inLabel
  generalize vertices s n N = k
  induction k with
  | zero => simp [outward,inward,Local.divide,reverseWord,word_zero]
  | succ k ih =>
    rw [outward_succ,inward_succ,ih.1,ih.2]
    have e (i : ℕ) : via w d u u i=u :=
      position_self (Numbers.fin _) (localStep w d n N) u _ _
    rw [fStep,bStep,e k,e (k+1),east,west,if_pos rfl,if_pos rfl,divide_one p,one_mul]
    exact ⟨rfl,rfl⟩

end WilliamsSSE.Paper.Machine
end
