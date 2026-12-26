import Paper.Counters
import Paper.StairWord

/-!
# The signed evaluation in Section 21

The integer comparison is a sum of finite periodic counts on pairs of
short lists with a uniform counter bound. The integer matrices in each
term are obtained by exact divisions at adjacent triangular bases.
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Stairs
open Matrix Minors Counting
open WilliamsSSE.Signed (Chain)
variable {r l N : ℕ} {T U B R : M r}

def value (N l : ℕ) (T : M r) (C : ℕ → M r) : SG.Vector N :=
  ∑ k ∈ Finset.range l, ∑ i : Fin N, ∑ x : Records N r r (i.val+1),
    contribution N (forward C k) (reverse T C k) (i.val+1) x

theorem bill_value (N l : ℕ) (T : M r) (C : ℕ → M r) :
    bill (SG.rule N) T C l = value N l T C :=
  Finset.sum_congr rfl (fun k _ => evaluation N (forward C k) (reverse T C k))

theorem computation (u : T.det ≠ 0) (e : T*U=U*B) (v : U*R=T^l) (p : 0 < l) (N : ℕ) :
    ∃ c : ∀ i j, Recipe (enlarged T U i) (gcds (enlarged T U i)) j,
      let C := chain c l
      (∀ i j, (c i j).count ≤ Nat.clog 2 T.det.natAbs + 1) ∧
      (∀ k, C k * forward C k = C (k+1) ∧ C (k+1) * reverse T C k = T*C k) ∧
      (∀ i x y, (C i).det ∣ ((C i).adjugate * C (i+1)) x y ∧
        (C (i+1)).det ∣ ((C (i+1)).adjugate * (T*C i)) x y) ∧
      (∀ d, d ≤ N → Fintype.card (Records N r r d) ≤ 2^counter N r r) ∧
      Chain (SG.rule N) T B U (value N l T C) ∧
      ∀ a, Chain (SG.rule N) T B U a → a = value N l T C := by
  obtain ⟨c,g,h,_,x,q⟩ := signed (G:=SG.Vector N) u e v p
  have w := q (SG.rule N)
  rw [bill_value] at w
  exact ⟨c,g,h,x,fun _ hd => counter_size N r r hd,w,fun _ t => WilliamsSSE.Signed.unique t w⟩

end WilliamsSSE.Paper.Stairs
end
