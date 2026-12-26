import Paper.RenewalGraph

/-! # The minimum period of a renewal graph -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Renewal
open Williams Williams.Components Signed Periods Finset Matrix
variable {h m d k s : ℕ} {p : ℕ → ℕ}

variable [NeZero d]

theorem rises {x : Signal d (m+1)} (a : Fits (graph m p) x) (i : Fin d)
    (z : (x (i+1)).1 ≠ 0) :
    (x (i+1)).1.val = (x i).1.val+1 := by
  have y := a i
  by_contra e
  simp [graph,z,e] at y

theorem origin (x : Point d (graph m p)) : ∃ i, (x.val i).1 = 0 := by
  by_contra! e
  obtain ⟨i,_,h⟩ := exists_max_image univ (fun q => (x.val q).1.val) univ_nonempty
  have u := h (i+1) (mem_univ _)
  rw [rises x.property _ (e _)] at u
  omega

open scoped Fin.CommRing Fin.NatCast in
theorem gap (b : Band h m p) (x : Point d (graph m p)) : h ≤ d := by
  obtain ⟨i,q⟩ := origin x
  have u (k : ℕ) (a : k < h) : (x.val (i+(k:Fin d))).1.val = k := by
    induction k with
    | zero => simp [q]
    | succ k ih =>
      have e := ih (by omega)
      have z : (x.val (i+(k:Fin d)+1)).1 ≠ 0 := by
        intro v
        have s := x.property (i+(k:Fin d))
        rw [v,back,e,b.blank _ a] at s
        omega
      rw [Nat.cast_succ,← add_assoc,rises x.property _ z,e]
  by_contra! v
  have z := u d v
  rw [Fin.natCast_self,add_zero,q,Fin.val_zero] at z
  exact NeZero.ne d z.symm

theorem empty (b : Band h m p) (v : d < h) : IsEmpty (Point d (graph m p)) :=
  ⟨fun x => v.not_ge (gap b x)⟩

theorem zero_count (b : Band h m p) (v : d < h) : Periods.count d (graph m p) = 0 := by
  let _ : IsEmpty (Exact d (graph m p)) := ⟨fun x => (empty b v).false x.val⟩
  simp [Periods.count]

theorem trivial_group {A : Mat m m} {k : ℕ}
    (v : ∀ i : Fin k, Periods.count (i.val+1) A = 0) : SG.group A k = ⊥ := by
  apply le_bot_iff.mp
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨i,u⟩
  have z : Periods.count (i.val+1) A = 0 := v i
  rcases u with ⟨h,_⟩ | ⟨h,_⟩ <;> omega

theorem no_observations (b : Band h m p) (e : k < h) : SG.group (graph m p) k = ⊥ := by
  apply trivial_group
  exact fun i => zero_count b (by omega)

end WilliamsSSE.Paper.Renewal
