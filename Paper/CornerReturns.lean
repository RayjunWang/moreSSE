import Paper.CornerTorus
import Paper.CornerState

/-! # Independent return times on a radical layer -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order Module
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f g x y z t : E} {n m k j h : ℕ} {π : E →+* F}
variable {O : Object Λ z e} {u v : Loop O} {I : Ideal E}
  {P : Subgroup (Loop O)}
variable [Algebra ℚ E] {s H B r L : ℕ} {o : Basis (Fin s) ℚ E}

theorem return_basis {d : ℕ} (p : 1≤k)
    (a : Fin d → E) (l : ∀ i, Box Λ o I e H (a i))
    (j : ∀ i, ∃ j, 0<j ∧ j≤n ∧ j • a i ∈ represented P I p)
    (c : Fin d → ℚ) :
    ∃ y ∈ represented P I p, Rounded Λ o I e (d*(n*H)) ((∑ i, c i • a i)+y) := by
  choose M z b g using j
  let t (i : Fin d) := Radical.correction (M i) (c i) • a i
  refine ⟨∑ i, t i,(represented P I p).sum_mem (fun i _ => change_terms p (g i) _),?_⟩
  rw [← Finset.sum_add_distrib]
  have h := Rounded.sum Finset.univ (fun i => c i • a i+t i) (fun i _ =>
    ((l i).round (z i) (c i)).mono (Nat.mul_le_mul_right H (b i)))
  rwa [Finset.card_univ,Fintype.card_fin] at h

theorem return_level [I.IsTwoSided] (w : Reduction Λ Ω π z h) (i : ∀ x ∈ I, π x = 0)
    (a : Forms.Integral Λ.toAddSubgroup o) (m : Forms.ProductBound o r)
    (q : Cover Λ o H I) (l : limited o B e)
    (g : ∀ v : Loop O, Cleared Λ z 0 v.val.forward v.val.back → ∃ j, 0<j ∧ j≤n ∧ v^j ∈ P)
    (p : 1≤k) (kh : k<h) (u : x ∈ partOf (I^k) e) :
    ∃ y ∈ represented P I p, Rounded Λ o I e (s*(n*cap s r B H h)) (x+y) := by
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨β,b,j⟩ := small_lattice a ((q.power m k).project m O.idemp O.mem l)
    let D := partOf (I^(k+1)) e
    let F := fun j => (β j).val
    have t (i : Fin (finrank ℚ D)) :
        F i ∈ I^(k+1) ∧ Arrow e e (F i) := (β i).property
    have o₁ (i : Fin (finrank ℚ D)) : F i ∈ I :=
      Ideal.pow_le_self (Nat.succ_ne_zero _) (t i).1
    have t₁ (i : Fin (finrank ℚ D)) : Box Λ o I e (cap s r B H h) (F i) := by
      refine ⟨⟨o₁ i,(t i).2⟩,b.1 i,fun y => (j i y).trans ?_⟩
      exact_mod_cast cap_le s r B H (by omega : k≤h)
    have t₂ (j : Fin (finrank ℚ D)) :
        ∃ m, 0<m ∧ m≤n ∧ m • F j ∈ represented P I p := by
      obtain ⟨v,hv,c⟩ := w.principal O (t j).2 (i _ (o₁ j)) (At.integral (b.1 j))
      rw [Nat.mul_zero] at c
      obtain ⟨m,h₀,h₁,h₂⟩ := g v c
      rw [← hv]
      exact ⟨m,h₀,h₁,represented_multiple p (by rw [hv];exact (t j).1) h₂⟩
    let y : D := ⟨x,u⟩
    obtain ⟨v,hv,c⟩ := return_basis p F t₁ t₂ (β.repr y)
    have ex : ∑ j, β.repr y j • F j=x := by
      have r := congrArg D.subtype (β.sum_repr y)
      simp only [map_sum,map_smul] at r
      exact r
    rw [ex] at c
    have : FiniteDimensional ℚ E := Module.Finite.of_basis o
    have bound : finrank ℚ D ≤ s := by
      simpa only [finrank_eq_card_basis o,Fintype.card_fin] using D.finrank_le
    exact ⟨v,hv,c.mono (Nat.mul_le_mul_right _ bound)⟩

end WilliamsSSE.Paper.Corner
end
