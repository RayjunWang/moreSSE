import Paper.CoefficientPowers

/-! # Collect first over the integers and test powers after changing coefficients -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Coefficients
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
variable {R S T G J : Type} [CommRing R] [CommRing S] [CommRing T] [Group G] [Group J]
variable {t η a b : R} {i j k l p : ℕ} {α : ℕ × ℕ} {m : ℤ}
variable {f : R →+* S} {g : St R →* G} {u v z : St R}

variable {F : Finset (ℕ × ℕ)} {q : St S →* J}

theorem remove_spare (h : Packed g η p (insert (p,p) F) u) : Packed g η p F u := by
  induction h with
  | lost h => exact .lost h
  | @basic β w ok =>
    rcases Finset.mem_insert.mp w with v|v
    · exact (ok v).elim
    exact .basic v ok
  | mul _ _ hu hv => exact hu.mul hv
  | inv _ hu => exact hu.inv

structure Pair (g : St R →* G) (q : St S →* J) (f : R →+* S) (η t : R) : Prop where
  htop : g (top η t)=1
  stop : q (push f (top η t))=1
  proj : ∀ x, g x=1 → project x=1
  check : ∀ x, q x=1 → project x=1
  transfer : ∀ x, g x=1 → q (push f x)=1

theorem Pair.same (a : Pair g q f η t) (e : g u=g v) : q (push f u) = q (push f v) := by
  have r := a.transfer (u*v⁻¹) (by rw [map_mul,map_inv,e,mul_inv_cancel])
  rwa [map_mul,map_inv,map_mul,map_inv,mul_inv_eq_one] at r

theorem project_same {x y : St S} (a : ∀ w, q w=1 → project w=1) (e : q x=q y) :
    project x=project y := by
  have r := a (x*y⁻¹) (by rw [map_mul,map_inv,e,mul_inv_cancel])
  rwa [map_mul,map_inv,mul_inv_eq_one] at r

theorem packed (d : Data t η) (a : Pair g q f η t) (h : Packed g η p F u)
    (e : project (push f u)=1) : q (push f u)=1 := by
  induction F using Finset.induction_on generalizing u with
  | empty => exact a.transfer _ h.empty
  | @insert α F ha ih =>
    by_cases eq : α=(p,p)
    · subst α
      exact ih (remove_spare h) e
    obtain ⟨m,v,hv,hqv⟩ := h.pull d a.htop eq
    have t1 : Tracks η α (basis η p α) 1 := by simpa using basis_test d eq eq
    have t2 := hv.untouched d a.proj eq ha
    have e' := a.same hqv
    have proj := (project_same a.check e').symm.trans e
    have w := tracks_map ((t1.int m).mul t2) proj
    rw [zero_add] at w
    rw [map_mul,map_zpow,map_mul,map_zpow,basis_power d q a.stop w eq,one_mul] at e'
    exact e'.trans (ih hv ((project_same a.check e').symm.trans e))

end WilliamsSSE.Paper.Coefficients
end
