import Paper.RadicalInverse

/-! # Rounding in the rational ideal gives integral units at all the vertices -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Radical
open Module
variable {R : Type} [Ring R] [Algebra ℚ R] {J : Ideal R}
  {x y : R} {c : Dual ℚ R} {a b : ℚ} {u : Rˣ} {n h : ℕ}
variable {A : Fin n → R} {f : Fin n → Dual ℚ R} {i j : Fin n}
  {U G : Type} [Group U] [Group G] [Finite G]
variable {B C T : ℕ}
variable {Λ : Subring R}

def combine (A : Fin n → R) : (Fin n → ℚ) →ₗ[ℚ] R where
  toFun x := ∑ i, x i • A i
  map_add' := by intros; simp [add_smul,Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.smul_sum,smul_smul]

theorem combine_apply (A : Fin n → R) (x : Fin n → ℚ) : combine A x = ∑ i, x i • A i := rfl

theorem Chart.decode (t : Chart J A f) (z : Fin n → ℚ) (j : Fin n) :
    f j (combine A z) = z j := by
  rw [combine_apply,map_sum]
  simp [t.delta]

theorem assemble (a : ∀ i, A i ∈ Λ) (z : Fin n → ℤ) :
    combine A (fun i => (z i:ℚ)) ∈ Λ := by
  rw [combine_apply]
  refine Λ.sum_mem fun i _ => ?_
  rw [Int.cast_smul_eq_zsmul]
  exact Λ.toAddSubgroup.zsmul_mem (a i) _

theorem Chart.inside (t : Chart J A f) (z : Fin n → ℚ) : combine A z ∈ J := by
  rw [combine_apply]
  refine J.sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact J.mul_mem_left _ (t.inJ i)

def Vertex (J : Ideal R) (f : Fin n → Dual ℚ R) (B T h : ℕ) (u : Λˣ) :=
  let g := embed Λ u
  Principal J (g:R) ∧ Bound f ((g:R)-1) B ∧ Bound f ((↑g⁻¹:R)-1) (height n B T h) ∧
    (∀ i, ∃ k : ℤ, f i ((g:R)-1) = k)

theorem vertex (t : Chart J A f) (q : Table f A T)
    (b : ∀ x ∈ J, x^h=0) (a : ∀ i, A i ∈ Λ)
    (z : Fin n → ℤ) (m : ∀ i, |z i| ≤ (B:ℤ)+1) :
    ∃ u : Λˣ, (embed Λ u:R) = 1 + combine A (fun i => (z i:ℚ)) ∧
      Vertex J f (B+1) T h u := by
  let y (i : Fin n) := (z i:ℚ)
  obtain ⟨u,k⟩ := lift (assemble a z) (b _ (t.inside y))
  have l : (embed Λ u:R)-1 = combine A y := by rw [k];change 1+combine A y-1 = _;abel
  have p : Principal J (embed Λ u:R) := by rw [Principal,l];exact t.inside y
  have g : Bound f ((embed Λ u:R)-1) (B+1) := by
    intro i
    rw [l,t.decode]
    unfold y
    exact_mod_cast m i
  refine ⟨u,k,p,g,inverse_bound t q b p g,fun i => ⟨z i,?_⟩⟩
  rw [l,t.decode]

theorem interpolate {P : R → Prop} (t : Chart J A f) (q : Table f A T)
    (b : ∀ x ∈ J, x^h=0) (a : ∀ i, A i ∈ Λ)
    (p : Principal J x) (g : Bound f (x-1) B) (c : Rounding.Between P)
    (v : ∀ u : Λˣ, Vertex J f (B+1) T h u → P (embed Λ u:R)) : P x := by
  have e : 1 + combine A (fun i => f i (x-1)) = x := by
    rw [combine_apply,t.expand _ p]
    abel
  rw [← e]
  refine Rounding.cube c 1 _ g ?_
  intro z m
  obtain ⟨u,k,w⟩ := vertex t q b a z m
  rw [← k]
  exact v u w

omit [Algebra ℚ R] in
theorem multiplier {F : Type} [Field F] (e : R →+* F) (b : ∀ x ∈ J, x^h=0)
    (p : Principal J x) : e x = 1 := by
  have u : (e x-1)^h=0 := by rw [← map_one e,← map_sub,← map_pow,b _ p,map_zero]
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero u)

end WilliamsSSE.Paper.Radical
end
