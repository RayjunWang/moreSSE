import Paper.Periods

/-! # A quadratic exponent for primitive matrices -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Primitive
open Williams Williams.Components Signed Periods Streams Growth Finset Matrix

variable {m p k d : ℕ} {A : Mat m m}

theorem cycle (h : PrimitiveGraph A) (j : Fin m) :
    ∃ d, 0 < d ∧ d ≤ m ∧ (A^d) j j ≠ 0 := by
  obtain ⟨_,(_|p),hp,e⟩ := h
  · omega
  have x := e j j
  rw [pow_succ] at x
  obtain ⟨u,f,g⟩ := via x
  obtain ⟨a,b,c⟩ := shorten f
  rw [Fintype.card_fin] at b
  exact ⟨a+1,by omega,b,by rw [pow_succ]; exact through c g⟩

theorem later_pos (hp : 0 < p) (w : ∀ i j, (A^p) i j ≠ 0)
    (e : p ≤ k) (i j : Fin m) : (A^k) i j ≠ 0 := by
  induction k,e using Nat.le_induction generalizing i with
  | base => exact w i j
  | succ n _ ih =>
    have y := w i i
    rw [← Nat.sub_add_cancel hp,pow_succ'] at y
    obtain ⟨v,f,_⟩ := via y
    rw [pow_succ']
    exact through f (ih v)

theorem laps {j : Fin m} (h : (A^d) j j ≠ 0) (l : ℕ) : (A^(d*l)) j j ≠ 0 := by
  induction l with
  | zero => simp
  | succ l ih => rw [Nat.mul_succ]; exact path_join ih h

theorem positive (h : PrimitiveGraph A) (e : m*m ≤ k) (i j : Fin m) :
    (A^k) i j ≠ 0 := by
  obtain ⟨d,hd,l,c⟩ := cycle h j
  obtain ⟨_,p,hp,t⟩ := h
  have r : p ≤ k+d*p := by have := Nat.le_mul_of_pos_left p hd; omega
  obtain ⟨a,ha,y,z⟩ := residue_short hd (later_pos hp t r i j)
  rw [Fintype.card_fin] at ha
  have lt := ha.trans_le ((Nat.mul_le_mul_right m l).trans e)
  rw [Nat.add_mul_mod_self_left] at y
  have dvd : d ∣ k - a := by
    have f := Nat.mod_add_div k d
    have g := Nat.mod_add_div a d
    refine ⟨k/d-a/d,?_⟩
    rw [Nat.mul_sub]
    omega
  obtain ⟨b,u⟩ := dvd
  have v := path_join z (laps c b)
  rwa [← u,Nat.add_sub_of_le lt.le] at v

theorem twice (h : PrimitiveGraph A) (e : ¬ (m = 1 ∧ A = 1)) :
    Double A (m*m+m*m) := by
  by_cases u : 2 ≤ m
  · exact double_of_two (positive h le_rfl) u
  obtain ⟨⟨i⟩,p,hp,t⟩ := h
  have l : m = 1 := by have := i.isLt; omega
  subst m
  have w : A 0 0 ≠ 0 := by
    simpa only [pow_one] using positive (A:=A) ⟨⟨i⟩,p,hp,t⟩ (k:=1) le_rfl 0 0
  have v : A 0 0 ≠ 1 := by
    intro x
    apply e
    refine ⟨rfl,?_⟩
    ext a b
    rw [Subsingleton.elim a 0,Subsingleton.elim b 0,Matrix.one_apply_eq,x]
  apply later (p:=1) _ (by decide) (by decide)
  intro a b
  rw [pow_one,Subsingleton.elim a 0,Subsingleton.elim b 0]
  omega

end WilliamsSSE.Paper.Primitive
