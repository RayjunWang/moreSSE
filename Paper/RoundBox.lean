import Paper.FormsTrace

/-! # Interpolation between integral choices with no bound on the input denominator -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Rounding
variable {I V : Type} [AddCommGroup V] [Module ℚ V]
  {B : ℕ} {x : I → ℚ} {a b : ℚ}

def Between (P : V → Prop) := ∀ u v : V, P u → P v →
  ∀ t : ℚ, 0 ≤ t → t ≤ 1 → P ((1-t) • u + t • v)

def Round (a b : ℚ) := b = ⌊a⌋ ∨ b = (⌊a⌋:ℚ)+1

theorem grid {P : (I → ℚ) → Prop} (c : Between P) (x : I → ℚ)
    (h : ∀ y, (∀ i, Round (x i) (y i)) → P y) (s : Finset I) (y : I → ℚ)
    (e : ∀ i ∈ s, y i=x i) (w : ∀ i ∉ s, Round (x i) (y i)) : P y := by
  classical
  induction s using Finset.induction_on generalizing y with
  | empty => exact h y fun i => w i (by simp)
  | @insert i s hi ih =>
    let z (a : ℚ) := Function.update y i a
    have q (a : ℚ) (u : Round (x i) a) : P (z a) := by
      apply ih
      · intro j jh
        have n : j ≠ i := by rintro rfl; exact hi jh
        simpa [z,n] using e j (Finset.mem_insert_of_mem jh)
      intro j jh
      by_cases t : j=i
      · simpa [z,t] using u
      simpa [z,t] using w j (by simp [t,jh])
    let d : ℚ := ⌊x i⌋
    have l : 0 ≤ x i-d := sub_nonneg.mpr (Int.floor_le _)
    have r : x i-d ≤ 1 := sub_le_iff_le_add'.mpr (Int.lt_floor_add_one _).le
    have g := c _ _ (q d (.inl rfl)) (q (d+1) (.inr rfl)) _ l r
    convert g using 1
    ext j
    by_cases t : j=i
    · subst j
      simp [z,e i (Finset.mem_insert_self ..)]
      ring
    simp [z,t]
    ring

theorem integral (m : |a| ≤ B) (t : Round a b) :
    ∃ z : ℤ, |z| ≤ (B:ℤ)+1 ∧ b=z := by
  rw [abs_le] at m
  have e : -(B:ℤ) ≤ ⌊a⌋ := Int.le_floor.mpr (by push_cast; exact m.1)
  have f : ⌊a⌋ ≤ (B:ℤ) := Int.floor_le_floor m.2 |>.trans (by simp)
  rcases t with rfl|rfl
  · exact ⟨_,abs_le.mpr (by constructor <;> omega),rfl⟩
  · exact ⟨⌊a⌋+1,abs_le.mpr (by constructor <;> omega),by simp⟩

theorem interpolate [Fintype I] {P : (I → ℚ) → Prop} (c : Between P)
    (m : ∀ i, |x i| ≤ B)
    (h : ∀ z : I → ℤ, (∀ i, |z i| ≤ (B:ℤ)+1) → P (fun i => (z i:ℚ))) : P x := by
  refine grid c x ?_ Finset.univ x (fun _ _ => rfl) (by simp)
  intro y hy
  choose z v e using fun i => integral (m i) (hy i)
  rw [funext e]
  exact h _ v

theorem affine {P : V → Prop} (c : Between P) (v : V) (f : (I → ℚ) →ₗ[ℚ] V) :
    Between (fun y => P (v+f y)) := by
  intro u w i j t ht tu
  have a := c _ _ i j t ht tu
  rw [smul_add,smul_add,add_add_add_comm,← add_smul,sub_add_cancel,one_smul] at a
  rwa [map_add,map_smul,map_smul]

theorem cube [Fintype I] {P : V → Prop} (c : Between P) (v : V)
    (f : (I → ℚ) →ₗ[ℚ] V) (m : ∀ i, |x i| ≤ B)
    (h : ∀ z : I → ℤ, (∀ i, |z i| ≤ (B:ℤ)+1) → P (v+f (fun i => (z i:ℚ)))) : P (v+f x) :=
  interpolate (affine c v f) m h

end WilliamsSSE.Paper.Rounding
