import Paper.FibreRing

/-! # The normal subgroup of one-sided kernel lifts -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fibre
open Williams Williams.Restriction Williams.Restriction.Stable Matrix
open Williams.Congruence (Displays extend)
open Williams.Stability (pad)
open Williams.Depth (Word)
universe u
variable {R S : Type*} [CommRing R] [CommRing S]
  {n : Type u} [Fintype n] [DecidableEq n] {l : n ↪ ℕ}
  {z w : St R} {A B : Matrix n n R}
variable (φ : R →+* S)

/-- Elements with a lift to the double which projects to one
in the second coordinate. -/
def fibre : Subgroup (St R) :=
  (push (snd φ)).ker.map (push (fst φ))

theorem mem_fibre {z : St R} : z ∈ fibre φ ↔
    ∃ w, push (fst φ) w = z ∧ push (snd φ) w = 1 := by
  change (∃ w, push (snd φ) w = 1 ∧ push (fst φ) w = z) ↔ _
  exact exists_congr fun _ => and_comm

def diagMap : R →+* dbl φ := algebraMap R (dbl φ)

theorem diag_first (z : St R) : push (fst φ) (push (diagMap φ) z) = z := by
  have h : (fst φ).comp (diagMap φ) = RingHom.id R := RingHom.ext (fun _ => rfl)
  rw [← MonoidHom.comp_apply, push_comp, h, push_id, MonoidHom.id_apply]

theorem diag_second (z : St R) : push (snd φ) (push (diagMap φ) z) = z := by
  have h : (snd φ).comp (diagMap φ) = RingHom.id R := RingHom.ext (fun _ => rfl)
  rw [← MonoidHom.comp_apply, push_comp, h, push_id, MonoidHom.id_apply]

instance fibre_normal : (fibre φ).Normal where
  conj_mem z hz w := by
    obtain ⟨u,hu,h⟩ := (mem_fibre φ).mp hz
    apply (mem_fibre φ).mpr
    refine ⟨push (diagMap φ) w * u * (push (diagMap φ) w)⁻¹,?_,?_⟩
    · rw [map_mul, map_mul, map_inv, diag_first, hu]
    · rw [map_mul, map_mul, map_inv, h, mul_one, mul_inv_cancel]

def modFibre : St R →* St R ⧸ fibre φ := QuotientGroup.mk' _

theorem mod_zero {z : St R} : modFibre φ z = 1 ↔ z ∈ fibre φ :=
  QuotientGroup.eq_one_iff z

theorem mod_equal (i j : ℕ) {x y : R} (he : φ x = φ y) :
    modFibre φ (root i j x) = modFibre φ (root i j y) := by
  by_cases h : i = j
  · subst j; rw [Stable.diag, Stable.diag]
  apply mul_inv_eq_one.mp
  rw [← map_inv, ← map_mul]
  apply (mod_zero φ).mpr
  apply (mem_fibre φ).mpr
  let a : dbl φ := ⟨(x,y), he⟩
  refine ⟨root i j a * push (diagMap φ) (root i j y)⁻¹,?_,?_⟩
  · rw [map_mul, push_root, diag_first]
    rfl
  · rw [map_mul, push_root, diag_second]
    exact mul_inv_cancel _

end WilliamsSSE.Paper.Fibre
end
