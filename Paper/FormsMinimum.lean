import Paper.FormsConnect

/-! # Discrete coordinate projections of the lattice -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Forms
open Module WilliamsSSE.Lattice
variable {V ι : Type} [AddCommGroup V] [Module ℚ V]
  {L : AddSubgroup V} {T : ι → Endo V} {a : Gauge V}
  {C B : ℚ} {H n : ℕ} {b : Basis (Fin n) ℚ V} {i : Fin n}
  {v w : V}

theorem minimum {X : Type} (P : X → Prop) (f : X → ℚ) (h : 0 < H)
    (e : ∀ x, P x → ∃ z : ℤ, (H:ℚ) * f x = z) (u : ∃ x, P x ∧ f x = 1) :
    ∃ x, P x ∧ 0 < f x ∧ f x ≤ 1 ∧ ∀ y, P y → 0 < f y → f x ≤ f y := by
  classical
  let Q (k : ℕ) := 0 < k ∧ ∃ x, P x ∧ (H:ℚ) * f x = k
  obtain ⟨x,p,t⟩ := u
  have b : Q H := ⟨h,x,p,by rw [t,mul_one]⟩
  have q : ∃ n, Q n := ⟨H,b⟩
  obtain ⟨z,w,l,c⟩ := Nat.find_spec q
  have hp : (0:ℚ) < H := by exact_mod_cast h
  refine ⟨w,l,?_,?_,?_⟩
  · apply (mul_lt_mul_iff_right₀ hp).mp
    rw [mul_zero,c]
    exact_mod_cast z
  · apply (mul_le_mul_iff_right₀ hp).mp
    rw [mul_one,c]
    exact_mod_cast Nat.find_min' q b
  intro y k r
  obtain ⟨m,t⟩ := e _ k
  have mp : 0 < m := by
    have : (0:ℚ) < m := t ▸ mul_pos hp r
    exact_mod_cast this
  have yq : Q m.toNat := ⟨by omega,y,k,by rw [t];exact_mod_cast (Int.toNat_of_nonneg mp.le).symm⟩
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [c,t]
  exact_mod_cast (show (↑(Nat.find q):ℤ) ≤ m by have := Nat.find_min' q yq; omega)

def Initial (L : AddSubgroup V) (b : Basis (Fin n) ℚ V) (k : ℕ) (v : V) :=
  v ∈ L ∧ ∀ j : Fin n, k ≤ j.val → b.repr v j = 0

def Pivot (L : AddSubgroup V) (b : Basis (Fin n) ℚ V) (i : Fin n) (v : V) :=
  Initial L b (i.val+1) v ∧ 0 < b.repr v i ∧ b.repr v i ≤ 1 ∧
    ∀ w, Initial L b (i.val+1) w → 0 < b.repr w i → b.repr v i ≤ b.repr w i

theorem first (g : Grid (Fin n) B H) (h : SmallBasis L a B b) (r : Regular L T C a)
    (i : Fin n) : ∃ v, Pivot L b i v := by
  apply minimum (Initial L b (i.val+1)) (fun v => b.repr v i)
    (den_pos H (Fintype.card (Fin n)))
  · exact fun _ t => integral_coord g h r t.1 i
  refine ⟨b i,⟨h.belongs i,?_⟩,by simp⟩
  intro j e
  have ne : i ≠ j := by omega
  simp [ne]

end WilliamsSSE.Paper.Forms
end
