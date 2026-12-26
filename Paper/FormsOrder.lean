import Paper.FormsExact
import Mathlib.RingTheory.SimpleModule.Basic

/-! # A semisimple order and its rational multiplication table -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Forms
open Module WilliamsSSE.Lattice
variable {V ι : Type} [AddCommGroup V] [Module ℚ V]
  {L : AddSubgroup V} {T : ι → Endo V} {a : Gauge V}
  {C B R : ℚ} {H n : ℕ} {b : Basis (Fin n) ℚ V} {i : Fin n}
  {v w : V}
variable {d e : Basis (Fin n) ℚ V} {A U : Matrix (Fin n) (Fin n) ℤ}
  {F G : Endo V}
open Matrix
variable {N K : ℕ} {c : Gauge V}
open WilliamsSSE.Order
variable {E : Type} [Ring E] [Algebra ℚ E] [Fintype ι]
  {o : Basis ι ℚ E} {q : ι → E} {g d₀ : ℕ}

theorem perfect_of_semisimple [FiniteDimensional ℚ E] [IsSemisimpleRing E] : Perfect E := by
  intro x h
  obtain ⟨e,i,p⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (Ideal.span ({x} : Set E))
  have w : e ∈ Ideal.span ({x} : Set E) := by rw [p]; exact Ideal.subset_span (by simp)
  obtain ⟨u,t⟩ := Ideal.mem_span_singleton'.mp w
  have y : e = 0 := isTrace.proj i (by rw [← t,regular_mul]; exact h u)
  have f : x ∈ Ideal.span ({x} : Set E) := Ideal.subset_span (by simp)
  rw [p,y] at f
  simpa using f

def work (s g : ℕ) := 1+s*g
def bound (s n g d : ℕ) := 2+n+work s g+(s*s*d)*(work s g*(3^n*work s g))

def ProductBound (o : Basis ι ℚ E) (g : ℕ) : Prop :=
  ∀ i j k, |o.repr (o i * o j) k| ≤ (g:ℚ)
def DualBound (o : Basis ι ℚ E) (q : ι → E) (d : ℕ) : Prop :=
  ∀ i j, |o.repr (q i) j| ≤ (d:ℚ)

theorem order_rules (ρ : E →ₐ[ℚ] Endo V) (z : ProductBound o g) :
    Rules (marked o 1 ρ) (work (Fintype.card ι) g) := by
  classical
  have u (i : Option ι) : ∃ w : Option ι → ℚ, (∑ k, |w k|) ≤ (work (Fintype.card ι) g:ℚ) ∧
      marked o 1 ρ i = ∑ k, w k • marked o 1 ρ k :=
    ⟨fun j => if i=j then 1 else 0,by cases i <;> simp [apply_ite abs,work] <;> positivity,by simp⟩
  refine ⟨by positivity,⟨none,ρ.map_one⟩,?_⟩
  rintro (_|i) (_|j)
  · rw [marked,map_one,one_mul]
    simpa [marked] using u none
  · rw [marked,map_one,one_mul]
    exact u (some j)
  · rw [show marked o 1 ρ none = 1 from ρ.map_one,mul_one]
    exact u (some i)
  · refine ⟨fun k => k.elim 0 (o.repr (o i * o j)),?_,?_⟩
    · rw [Fintype.sum_option]
      simpa [work] using (Finset.sum_le_sum (s:=Finset.univ) fun k _ => z i j k).trans
        (le_add_of_nonneg_left (show (0:ℚ) ≤ 1 from zero_le_one))
    · have p := congrArg ρ (o.sum_repr (o i*o j))
      simp only [map_sum,map_smul,map_mul] at p
      simpa [Fintype.sum_option,marked] using p.symm

end WilliamsSSE.Paper.Forms
end
