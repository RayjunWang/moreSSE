import Paper.Observed

/-! # From a weighted edge to an actual path with no intervening mark -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Decoration
open Williams Williams.Subdivision WilliamsSSE.Periods
open Matrix
variable {I J K : Type} {a b d m n i : ℕ}
  {A : Matrix I I ℕ} {F : ℕ → Matrix I I ℕ} {x y z : I}
open scoped Fin.CommRing Fin.NatCast

structure Segment (A : Matrix I I ℕ) (x y : I) (d : ℕ) where
  v : ℕ → I
  first : v 0 = x
  last : v d = y
  step : ∀ i, i < d → 0 < A (v i) (v (i+1))

def Segment.join (u : Segment A x y a) (w : Segment A y z b) : Segment A x z (a+b) where
  v i := if i < a then u.v i else w.v (i-a)
  first := by
    split
    · exact u.first
    · rename_i h
      have e : a = 0 := by omega
      rw [Nat.zero_sub,w.first,← u.last,congrArg u.v e,u.first]
  last := by simp [w.last]
  step i hi := by
    by_cases h : i < a
    · rw [if_pos h]
      split
      · exact u.step i h
      · rename_i b
        have c : i+1 = a := by omega
        rw [show i+1-a = 0 by omega, w.first.trans (u.last.symm.trans (congrArg u.v c.symm))]
        exact u.step i h
    · rw [if_neg h,if_neg (by omega : ¬ i+1 < a),show i+1-a=i-a+1 by omega]
      exact w.step _ (by omega)

theorem Segment.of_power [Fintype I] [DecidableEq I] (t : (A^d) x y ≠ 0) :
    Nonempty (Segment A x y d) := by
  induction d generalizing y with
  | zero =>
    have e : x=y := by by_contra h; simp [one_apply,h] at t
    exact ⟨fun _ => x,rfl,e,fun _ g => by omega⟩
  | succ d ih =>
    obtain ⟨j,w,s⟩ := Components.path_split t
    rw [pow_one] at s
    obtain ⟨p⟩ := ih w
    let v : Segment A j y 1 :=
      ⟨fun k => if k = 0 then j else y,rfl,rfl,fun k g => by
        rw [show k=0 by omega]
        exact Nat.pos_of_ne_zero s⟩
    exact ⟨p.join v⟩

theorem via_pos [Fintype J] {R : Matrix I J ℕ} {T : Matrix J K ℕ} {i : I} {j : K}
    (h : (R*T) i j ≠ 0) : ∃ l, R i l ≠ 0 ∧ T l j ≠ 0 := by
  by_contra! u
  apply h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro l _
  by_cases a : R i l = 0
  · rw [a,zero_mul]
  · rw [u l a,mul_zero]

theorem private_edge (s : Expansion F) (hd : 0 < d) (h : F (d-1) x y ≠ 0) :
    ∃ t : Segment s.graph (.inl x) (.inl y) d,
      ∀ i, 0 < i → i < d → ∃ j, t.v i = .inr j := by
  match d with
  | 0 => omega
  | 1 =>
    refine ⟨⟨fun k => if k = 0 then .inl x else .inl y,rfl,rfl,?_⟩,fun i p q => by omega⟩
    intro i e
    rw [show i=0 by omega]
    exact Nat.pos_of_ne_zero h
  | n+2 =>
    change F (n+1) x y ≠ 0 at h
    rw [s.coeff] at h
    obtain ⟨v,e,z⟩ := via_pos h
    obtain ⟨u,l,r⟩ := via_pos e
    obtain ⟨p⟩ := Segment.of_power r
    let w : ℕ → I ⊕ s.R := fun i =>
      if i=0 then .inl x else if i<n+2 then .inr (p.v (i-1)) else .inl y
    refine ⟨⟨w,rfl,by simp [w],?_⟩,?_⟩
    · rintro (_|i) hi
      · simp only [w,if_true,zero_add,Nat.one_ne_zero,if_false,
          show 1 < n+2 by omega,Nat.sub_self,p.first]
        exact Nat.pos_of_ne_zero l
      · by_cases q : i<n
        · simp only [w,Nat.succ_ne_zero,if_false,hi,if_true,
            show i+1+1<n+2 by omega,Nat.add_sub_cancel]
          exact p.step i q
        · have g : i=n := by omega
          subst i
          simp only [w,Nat.succ_ne_zero,if_false,hi,if_true,Nat.add_sub_cancel,
            p.last,lt_self_iff_false]
          exact Nat.pos_of_ne_zero z
    · intro i hi l
      exact ⟨_,show w i = .inr (p.v (i-1)) by simp [w,hi.ne',l]⟩

end WilliamsSSE.Paper.Decoration
end
