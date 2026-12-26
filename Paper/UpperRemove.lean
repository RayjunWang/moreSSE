import Paper.UpperCross

/-! # Reading and removing one entry of a lifted rectangle -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Upper
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Congruence Williams.Congruence.Slots Williams.Congruence.Character
open Williams.Restriction.Truncation WilliamsSSE.Bridge
open WilliamsSSE.Joint (even odd separate pack slots diagBlock)
variable {R S : Type} [CommRing R] [CommRing S] {i j k l : ℕ}
  {z y u v : St R}

namespace Rectangle
variable {s : Set (ℕ × ℕ)}

theorem extract (h : Rectangle s z) (i j : ℕ) :
    ∃ (a : R) (u : St R), Rectangle (s \ {(i,j)}) u ∧ z=root (even i) (odd j) a * u := by
  have zero : root (even i) (odd j) (0:R) = 1 := (family R).zero (separate i j)
  induction h with
  | one => exact ⟨0,1,.one,by rw [zero,one_mul]⟩
  | @elem k l h a =>
    by_cases e : (k,l) = (i,j)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact ⟨a,1,.one,(mul_one _).symm⟩
    exact ⟨0,root (even k) (odd l) a,.elem (by exact ⟨h,e⟩) a,by rw [zero,one_mul]⟩
  | mul _ _ a b =>
    obtain ⟨x,u,h,rfl⟩ := a
    obtain ⟨y,v,t,rfl⟩ := b
    have add : root (even i) (odd j) (x+y) = root (even i) (odd j) x * root (even i) (odd j) y :=
      (family R).add (separate i j) x y
    exact ⟨x+y,u*v,h.mul t,by rw [add,(h.comm i j y).mul_mul_mul_comm]⟩

theorem absent (h : Rectangle s z) (e : (i,j) ∉ s) (f : Vec R)
    (r : ∀ t, f (odd t) = single j 1 t) :
    project z f (even i) = f (even i) := by
  induction h generalizing f with
  | one => simp
  | @elem k l h a =>
    rw [project_root (separate _ _)]
    by_cases b : k=i
    · subst k
      have u : j ≠ l := fun t => e (t.symm ▸ h)
      rw [transv_eq,r,single_ne u,mul_zero,zero_add]
    rw [transv_ne (even.injective.ne b)]
  | mul _ q a b =>
    rw [map_mul,Equiv.Perm.mul_apply,a _ (fun t => (q.fixed t f).trans (r t)),b _ r]

theorem erase (h : Rectangle s z) (p : project z=1) (i j : ℕ) :
    Rectangle (s \ {(i,j)}) z := by
  obtain ⟨a,u,q,rfl⟩ := h.extract i j
  let f : Vec R := single (odd j) 1
  have w (t : ℕ) : f (odd t) = single j 1 t := by simp [f,single,odd.injective.eq_iff]
  have e : project (root (even i) (odd j) a * u) f (even i) = f (even i) := by rw [p];rfl
  rw [map_mul,Equiv.Perm.mul_apply,project_root (separate _ _),transv_eq,q.fixed,w,
    single_eq,mul_one,q.absent (i:=i) (j:=j) (by simp) f w,add_eq_right] at e
  have zero : root (even i) (odd j) (0:R) = 1 := (family R).zero (separate i j)
  rw [e,zero,one_mul]
  exact q

theorem injective (h : Rectangle s z) (p : project z=1) : z=1 := by
  obtain ⟨f,g⟩ := h.finite
  clear h
  induction f using Finset.induction_on with
  | empty =>
    have b (v : St R) (m : Rectangle ∅ v) : v=1 := by
      induction m with
      | one => rfl
      | elem e _ => exact (Set.notMem_empty _ e).elim
      | mul _ _ x y => rw [x,y,one_mul]
    rw [Finset.coe_empty] at g
    exact b z g
  | @insert a f _ ih =>
    obtain ⟨i,j⟩ := a
    apply ih
    refine (g.erase p i j).mono ?_
    intro v e
    exact (Finset.mem_insert.mp e.1).resolve_left e.2

end Rectangle

end WilliamsSSE.Paper.Upper
end
