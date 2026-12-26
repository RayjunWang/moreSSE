import Paper.RadicalFlag

/-! # Integral corrections that vanish in a specified finite quotient -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Radical
open Module
variable {R : Type} [Ring R] [Algebra ℚ R] {J : Ideal R}
  {x y : R} {c : Dual ℚ R} {a b : ℚ} {u : Rˣ} {n h : ℕ}
variable {A : Fin n → R} {f : Fin n → Dual ℚ R} {i j : Fin n}
  {U G : Type} [Group U] [Group G] [Finite G]

def Reduced (f : Fin n → Dual ℚ R) (b r : ℕ) (z : R) :=
  ∀ j : Fin n, j.val < r → 0 ≤ f j (z-1) ∧ f j (z-1) < b

theorem move (t : Triangular J A f) (p : Principal J x)
    (r : Reduced f (Nat.card G) i.val x)
    (ρ : U →* Rˣ) (φ : U →* G) (z : U) (l : (ρ z:R)=1+A i) :
    ∃ v : U, φ v=1 ∧ Principal J ((ρ v:R)*x) ∧
      Reduced f (Nat.card G) (i.val+1) ((ρ v:R)*x) := by
  let b := Nat.card G
  let k := correction b (f i (x-1))
  have w (j : Fin n) (u : j ≤ i) :
      Shift J (f j) ((ρ (z^k)):R) (k*(if j=i then 1 else 0)) := by
    rw [map_zpow]
    exact t.direction u l k
  refine ⟨z^k,subgroup φ z _ _ pow_card_eq_one',(w i le_rfl).base.mul p,?_⟩
  intro j e
  have u : j ≤ i := Nat.lt_succ_iff.mp e
  rw [(w j u).change _ p]
  by_cases h : j=i
  · subst j
    rw [if_pos rfl,mul_one]
    exact reduce Nat.card_pos _
  rw [if_neg h,mul_zero,add_zero]
  exact r j (show j < i from lt_of_le_of_ne u h)

theorem reduce_initial (t : Triangular J A f) (p : Principal J x)
    (ρ : U →* Rˣ) (φ : U →* G) (z : ∀ i, ∃ u : U, (ρ u:R) = 1+A i) (m : ℕ) (h : m ≤ n) :
    ∃ v : U, φ v=1 ∧ Principal J ((ρ v:R)*x) ∧
      Reduced f (Nat.card G) m ((ρ v:R)*x) := by
  induction m with
  | zero =>
    exact ⟨1,map_one φ,by simpa using p,fun _ y => False.elim (Nat.not_lt_zero _ y)⟩
  | succ m ih =>
    obtain ⟨v,i,q,r⟩ := ih (by omega)
    obtain ⟨u,e⟩ := z ⟨m,h⟩
    obtain ⟨w,j,a,c⟩ := move (i:=⟨m,h⟩) t q r ρ φ u e
    refine ⟨w*v,by rw [map_mul,j,i,mul_one],?_⟩
    rw [map_mul,Units.val_mul,mul_assoc]
    exact ⟨a,c⟩

theorem reduction (t : Triangular J A f) (p : Principal J x)
    (ρ : U →* Rˣ) (φ : U →* G) (z : ∀ i, ∃ u : U, (ρ u:R) = 1+A i) :
    ∃ v : U, φ v=1 ∧ Principal J ((ρ v:R)*x) ∧
      ∀ i, |f i ((ρ v:R)*x-1)| ≤ (Nat.card G:ℚ) := by
  obtain ⟨v,i,q,r⟩ := reduce_initial t p ρ φ z n le_rfl
  exact ⟨v,i,q,fun j => (abs_of_nonneg (r j j.isLt).1).trans_le (r j j.isLt).2.le⟩

end WilliamsSSE.Paper.Radical
end
