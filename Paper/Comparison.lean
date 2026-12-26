import Paper.Symbols

/-!
# Identification of the algebraic comparison with the periodic vector

At positive level N the additive coordinates of a relative class can be
read by the charge of companions for all sufficiently large delays.
This is independent of the chosen lifts and labeling. The multiplicative
basis used by encode consists of inverses of the Dennis--Stein symbols.
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Layers

open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer Williams.StationaryTriangles
open WilliamsSSE.Bridge WilliamsSSE.Rotation WilliamsSSE.Detection
open Matrix Polynomial Filter WilliamsSSE.Delay

variable {N k : ℕ}

theorem encode_zero (hn : 0 < N) : encode hn 0 = 1 := by simp [encode]

theorem encode_neg (hn : 0 < N) (v : SG.Vector N) :
    encode hn (-v) = (encode hn v)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← encode_add,neg_add_cancel,encode_zero])

/-- In the paper the generator h_{i+1} is the *negative* rotation. -/
theorem symbol_basis (hn : 0 < N) (i : ℕ) (hi : 0 < i) :
    (encode hn (-SG.rotation N (i+1) 1)).val =
      Symbols.ds (tau N ^ i) (tau N) (geometric (tau N * tau N ^ i) N) := by
  have one : (1 : Fin (i+1)).val = 1 := by
    change 1 % (i+1) = 1
    exact Nat.mod_eq_of_lt (by omega)
  rw [encode_neg,Subgroup.coe_inv,encode_rotation,Symbols.rotation_symbol N i hi,
    one,pow_one,inv_inv]

variable {I : Type} [Fintype I] [DecidableEq I] {e : I ↪ ℕ}
  {M : Type} [AddCommGroup M] [Module Z M]
  {P Q : Matrix I I Z} {g f : I → M}

theorem comparison (hn : 0 < N) (h : N < k)
    (c : Elementary.layer P 0 = 1) (b : Elementary.layer Q 0 = 1)
    (r : Model P g) (s : Model Q f) (sz : 4 ≤ Fintype.card I)
    (t : Lifts e (k+k) P Q g f) :
    ∀ᶠ H : ℕ in atTop, ∀ {m : ℕ} (o : Fin m ≃ Site H I),
      (encode hn (Stack.toll N o P Q g f)).val =
        push (downgrade (show N ≤ k+k by omega)) (t.relative (by omega)) := by
  have hk : 0 < k+k := by omega
  have le : N ≤ k+k := by omega
  obtain ⟨d,v,y⟩ := Rotation.padded t sz hk (det_initial b) s
  filter_upwards [price_formula h c b r s y] with H w
  intro m o
  have hv := eq_neg_of_add_eq_zero_left (w o)
  rw [hv,encode_neg,Subgroup.coe_inv,encode_amount,← combine_push le,v,map_inv,inv_inv]

theorem independent {l : ℕ} {d : I ↪ ℕ} (hn : 0 < N) (hk : N < k) (hl : N < l)
    (c : Elementary.layer P 0 = 1) (b : Elementary.layer Q 0 = 1)
    (r : Model P g) (s : Model Q f) (sz : 4 ≤ Fintype.card I)
    (t : Lifts e (k+k) P Q g f) (u : Lifts d (l+l) P Q g f) :
    push (downgrade (show N ≤ k+k by omega)) (t.relative (by omega)) =
      push (downgrade (show N ≤ l+l by omega)) (u.relative (by omega)) := by
  obtain ⟨H,v,w⟩ := ((comparison hn hk c b r s sz t).and (comparison hn hl c b r s sz u)).exists
  let o := (Fintype.equivFin (Site H I)).symm
  exact (v o).symm.trans (w o)

end WilliamsSSE.Paper.Layers
end
