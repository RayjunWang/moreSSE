import Paper.OrbitClass

/-! # A self-loop gives an explicit positive power of the restricted block -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Matrix Finset
variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℕ} {i j k : I}
  {m n p q d a b r t N : ℕ}

theorem stays {x y : ClassAt A i} (h : (A^n) x.val y.val ≠ 0) :
    (inside A i ^ n) x y ≠ 0 := by
  induction n generalizing y with
  | zero =>
    have e : x.val = y.val := by
      by_contra w
      simp [w] at h
    rw [Subtype.ext e]
    simp
  | succ n ih =>
    obtain ⟨j,b,c⟩ := Williams.Components.path_split h
    let a : ClassAt A i :=
      ⟨j,x.property.1.chain (path b),(path c).chain y.property.2⟩
    have t := ih (y:=a) b
    apply Williams.Components.path_join t
    rw [pow_one]
    rw [pow_one] at c
    exact c

theorem positive_inside (g : A i i ≠ 0) (x y : ClassAt A i) :
    0 < (inside A i ^ (2*Fintype.card I)) x y := by
  obtain ⟨u,b⟩ := x.property.2
  obtain ⟨v,c⟩ := y.property.1
  let m := 2*Fintype.card I - (u.val+v.val)
  have z : (A^m) i i ≠ 0 := by
    simpa only [one_mul] using Williams.Components.loop_repeat
      (q:=1) (A:=A) (x:=i) (by simpa using g) m
  apply Nat.pos_of_ne_zero
  apply stays
  rw [show 2*Fintype.card I = u.val+m+v.val by unfold m;omega]
  exact Williams.Components.path_join (Williams.Components.path_join b z) c

omit [DecidableEq I] in
theorem return_time (i : I) : 0 < 2 * Fintype.card I := by
  have _ : Nonempty I := ⟨i⟩
  exact Nat.mul_pos (by decide) Fintype.card_pos

end WilliamsSSE.Paper.Orbit
end
