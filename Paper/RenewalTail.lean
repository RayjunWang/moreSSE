import Paper.RenewalClock

/-! # Graphs with precisely the least periods d ≥ h -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Renewal
open Williams Williams.Components Signed Periods Finset Matrix
variable {h m d k s : ℕ} {p : ℕ → ℕ}

open scoped Fin.CommRing Fin.NatCast
variable [NeZero d]

def point (w : Split d h m s) : Signal d (m+1) :=
  fun i => (⟨age h s i.val,Nat.lt_succ_of_le (w.bounded i.isLt)⟩,if i+1 = 0 then 1 else 0)

theorem marked (w : Split d h m s) : Full (point w) := by
  intro t e
  simpa [point] using congrArg Prod.snd (e (-1))

theorem value_next (i : Fin d) : (i+1).val = (i.val+1)%d := by
  rw [Fin.val_add]
  change (i.val+1%d)%d = _
  rw [Nat.add_mod_mod]

theorem edges (b : Band h m p) (w : Split d h m s) :
    Fits (graph m p) (point w) := by
  intro i
  have u : (i+1).val = (i.val+1)%d := value_next i
  by_cases a : i.val+1 = d
  · rw [a,Nat.mod_self] at u
    have e : i+1=0 := Fin.ext u
    have o : (point w (i+1)).1 = 0 := Fin.ext (by
      change age h s (i+1).val = 0
      rw [u,w.young (Nat.zero_le s),Nat.zero_mod])
    rw [o,back]
    change (if i+1 = 0 then 1 else 0) < p (age h s i.val + 1)
    rw [if_pos e]
    exact b.many _ (w.last a) (Nat.succ_le_succ (w.bounded i.isLt))
  rw [Nat.mod_eq_of_lt (by omega : i.val+1 < d)] at u
  have e : i+1 ≠ 0 := by intro q;rw [q,Fin.val_zero] at u;omega
  change (if i+1 = 0 then 1 else 0) < _
  rw [if_neg e]
  rcases w.next i.val with v|⟨v,z⟩
  · rw [rise (by change age h s (i+1).val = age h s i.val+1; rw [u,v])]
    decide
  · have o : (point w (i+1)).1 = 0 := Fin.ext (by
      change age h s (i+1).val = 0
      rw [u,v])
    rw [o,back]
    exact lt_of_lt_of_le (by decide : 0 < 2)
      (b.many _ z.ge (Nat.succ_le_succ (w.bounded i.isLt)))

theorem periods (b : Band h m p) :
    0 < Periods.count d (graph m p) ↔ h ≤ d := by
  constructor
  · exact fun a => le_of_not_gt fun e => (zero_count b e).not_gt a
  intro e
  obtain ⟨s,w⟩ := split b e
  exact Nat.card_pos_iff.mpr ⟨⟨⟨⟨_,edges b w⟩,marked w⟩⟩,inferInstance⟩

theorem tail (b : Band (h+1) m p) : SG.Tail (graph m p) h :=
  fun _ _ hd => (periods b).mpr hd

end WilliamsSSE.Paper.Renewal
