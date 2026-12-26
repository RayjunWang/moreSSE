import Paper.Bilateral

/-!
# Every letter and every allowed pair extend to a two-sided path
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy
open scoped Classical
variable {G H K : Graph} {m n a b : ℕ}

def Full (G : Graph) : Prop := ∀ a : G.V, ∃ x : G.X, x.val 0 = a

theorem both_ways (p : ∀ a, ∃ b, G.edge b a) (q : ∀ a, ∃ b, G.edge a b) :
    Full G := by
  choose r hr using p
  choose s hs using q
  intro a
  let x : ℤ → G.V
    | .ofNat k => s^[k] a
    | .negSucc k => r^[k+1] a
  have hx (i : ℤ) : G.edge (x i) (x (i+1)) := by
    cases i with
    | ofNat k =>
      change G.edge (s^[k] a) (s^[k+1] a)
      rw [Function.iterate_succ_apply']
      exact hs _
    | negSucc k =>
      have hk : x (Int.negSucc k + 1) = r^[k] a := by
        cases k with
        | zero => rfl
        | succ j =>
          rw [show Int.negSucc (j+1) + 1 = Int.negSucc j by omega]
      rw [hk]
      change G.edge (r^[k+1] a) (r^[k] a)
      rw [Function.iterate_succ_apply']
      exact hr _
  exact ⟨⟨x,hx⟩,rfl⟩

theorem Full.pair (f : Full G) {a b : G.V} (e : G.edge a b) :
    ∃ x : G.X, x.val 0 = a ∧ x.val 1 = b := by
  obtain ⟨x,rfl⟩ := f a
  obtain ⟨y,rfl⟩ := f b
  let z (k : ℤ) := if k ≤ 0 then x.val k else y.val (k-1)
  have hz (k : ℤ) : G.edge (z k) (z (k+1)) := by
    unfold z
    rcases lt_trichotomy k 0 with h|rfl|h
    · rw [if_pos (by omega), if_pos (by omega)]
      exact x.property k
    · simpa using e
    · rw [if_neg (by omega), if_neg (by omega), add_sub_cancel_right]
      simpa using y.property (k-1)
  exact ⟨⟨z,hz⟩,by simp [z],by simp [z]⟩

end WilliamsSSE.Paper.Conjugacy
end
