import Paper.PhasePads

/-! # Producing a prescribed residue using the gcd of the periods -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PhaseOrder
open Matrix Williams Williams.Components
variable {I : Type} [Fintype I] [DecidableEq I]
  {A : Matrix I I ℕ} {x y : I} {n m d L p q g : ℕ}

theorem Difference.gcd {p q : ℕ} (u : Difference A x y p) (v : Difference A x y q) :
    Difference A x y (Nat.gcd p q) := by
  by_cases a : p=0
  · simpa [a] using v
  by_cases b : q=0
  · simpa [b] using u
  rcases le_total p q with e|e
  · rw [← Nat.gcd_sub_self_right e]
    exact Difference.gcd u (v.sub u e)
  rw [← Nat.gcd_sub_self_left e]
  exact Difference.gcd (u.sub v e) v
termination_by p+q
decreasing_by all_goals omega

theorem Difference.positive (u : Difference A x y g) (h : 0<L) :
    ∃ a, Pad A x y (L*a+g) := by
  obtain ⟨a,b,c⟩ := u
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  refine ⟨a,?_⟩
  rw [Nat.succ_mul,add_assoc]
  exact (b.multiple k).add c

theorem shift (h : Nat.ModEq g n d) (a : ℕ) (l : 0<L) :
    ∃ r, Nat.ModEq L (n+r*(L*a+g)) d := by
  have e : n+g*(d/g)=d+g*(n/g) := by
    change n%g=d%g at h
    have r := Nat.mod_add_div n g
    have s := Nat.mod_add_div d g
    omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
  let r := d/g+k*(n/g)
  refine ⟨r,?_⟩
  have u : n+r*((k+1)*a+g)=d+(k+1)*(r*a+g*(n/g)) := by
    calc
      _ = (n+g*(d/g)) + (k*g*(n/g)+(k+1)*r*a) := by dsimp [r];ring
      _ = _ := by rw [e];ring
  change (n+r*((k+1)*a+g))%(k+1)=d%(k+1)
  rw [u,Nat.add_mul_mod_self_left]

theorem padded (u : Gap A x p) (v : Gap A y q) (h : 0<L)
    (a : (A^n) x y ≠ 0) (b : Nat.ModEq (Nat.gcd p q) n d) :
    ∃ t, (A^t) x y ≠ 0 ∧ Nat.ModEq L t d := by
  have e := (Difference.first u y).gcd (Difference.last x v)
  obtain ⟨j,s⟩ := e.positive h
  obtain ⟨r,w⟩ := shift b j h
  exact ⟨_,(s.multiple r).apply a,w⟩

end WilliamsSSE.Paper.PhaseOrder
end
