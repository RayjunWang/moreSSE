import Paper.ObstructionLaws

/-! # Order-independence for omitted pivots followed by a fixed normalizer -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Locality
open Williams Williams.Restriction Williams.Restriction.Network
variable {R G : Type*} [CommRing R] [Group G]
  {N : Network} {D K L : List ℕ} {d r : ℕ}
  {t c : R} {X : Roots R G} {z : G}

theorem pivots (s : Separated N d D K) (ht : t^d = 0) (hn : (D++K).Nodup)
    (hr : r ∉ D++K) (hz : X.Rep z (normal (matrix N t) K r c)) (p : D.Perm L) :
    Legal (matrix N t) D ∧ Legal (matrix N t) L ∧
    X.Rep (X.sweep (matrix N t) K z D) (normal (matrix N t) (D++K) r c) ∧
    X.sweep (matrix N t) K z D = X.sweep (matrix N t) K z L := by
  have a := s.closed ht
  have b := holds N ht
  have u := a.reorder p []
  simp only [List.append_nil] at u
  have v := b.legal a
  have e : Restriction.Agree (rest (matrix N t) D) (matrix N t) K :=
    fun _ hi _ hj => b.same (s.through ht) hi hj
  have w := hz.normal_away (D:=D)
    (fun {_} hi hk => (List.nodup_append.mp hn).2.2 _ hi _ hk rfl)
    (show r ∉ D from fun h => hr (List.mem_append_left K h))
  rw [← e.normal_eq r c] at hz
  exact ⟨v,(u.rest_legal b).2.mp v,hz.sweep v hn hr,u.sweep b hn w⟩

end WilliamsSSE.Paper.Locality
end
