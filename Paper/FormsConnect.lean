import Paper.FormsLift

/-! # Short spanning sets and paths with polynomial-size radii -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Forms
open Module WilliamsSSE.Lattice
variable {V ι : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {L : AddSubgroup V} {T : ι → Endo V} {a b c x y : Gauge V}
  {C R M B D t u : ℚ} {j n : ℕ} {p z : Endo V}

theorem iterate (h : Model L T) (q : Splits T C R) (v : Threshold V C R M)
    (b₂ : 2 ≤ B) (s : Regular L T C a) (j : ℕ) (l : j ≤ finrank ℚ V) :
    ∃ b, Rich L T C j (radius M B j) b := by
  induction j with
  | zero => exact ⟨a,s,Nat.zero_le _⟩
  | succ j ih =>
    obtain ⟨u,w⟩ := ih (by omega)
    have e := b₂.trans (base_le v.two b₂ j)
    obtain ⟨y,f⟩ := available h q v e l w
    have z := f.gate_rich v.two e v.positive v.rank w
    rw [radius_next]
    exact ⟨y,z.1,z.2.trans (Submodule.finrank_mono (widen _ _ (gate_le v.two e)))⟩

theorem reduce (h : Model L T) (q : Splits T C R) (v : Threshold V C R M)
    (s : Regular L T C a) :
    ∃ b, Short L T C (radius M 2 (finrank ℚ V)) b := by
  obtain ⟨b,u⟩ := iterate h q v le_rfl s _ le_rfl
  exact ⟨b,u.full⟩

theorem increase (h : Model L T) (q : Splits T C R) (v : Threshold V C R M)
    (b₂ : 2 ≤ B) (s : Short L T C B a) (r : Short L T C B b)
    (j : ℕ) (l : j ≤ finrank ℚ V) : Chain L T C j (radius M B j) a b := by
  induction j with
  | zero =>
    have w := preliminary s.1 r.1 v.positive (by norm_num : (2:ℚ) ≤ 2)
    exact Path.map id (fun _ y => ⟨y.1,Nat.zero_le _⟩) (fun _ _ _ _ t => t) w
  | succ j ih =>
    rw [radius_next]
    exact rise_path h q v (b₂.trans (base_le v.two b₂ j)) l (ih (by omega))
      (fix v.two b₂ s.2 l) (fix v.two b₂ r.2 l)

theorem connect (h : Model L T) (q : Splits T C R) (v : Threshold V C R M)
    (b₂ : 2 ≤ B) (s : Short L T C B a) (r : Short L T C B b) :
    Path (Short L T C (radius M B (finrank ℚ V))) (Gauge.Near 2) a b :=
  Path.map id (fun _ e => e.full) (fun _ _ _ _ t => t) (increase h q v b₂ s r _ le_rfl)

end WilliamsSSE.Paper.Forms
end
