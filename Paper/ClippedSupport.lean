import Paper.RegisterAgrees

/-!
# Only a bounded prefix of each input tape can be inspected
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine

def Nearby (b : ℕ) (F G : Feed) : Prop :=
  ∀ k i, i ≤ 2^b → F k i = G k i

theorem Nearby.push {b : ℕ} {F G : Feed} (e : Nearby b F G) {u v : ℕ → ℕ}
    (h : ∀ i, i ≤ 2^b → u i = v i) : Nearby b (stack u F) (stack v G) := by
  rintro (_|k)
  · exact h
  · exact e k

theorem pages_agree {b : ℕ} (s t : (ℕ → ℕ) → ℕ → ℕ → ℕ)
    (step : ∀ u v, (∀ i, i ≤ 2^b → u i = v i) →
      ∀ l i, s u l i = t v l i) (l i : ℕ) : pages s l i = pages t l i := by
  induction l generalizing i with
  | zero => rfl
  | succ l ih => exact step _ _ (fun j _ => ih j) l i

theorem Term.locality (p : Term) {b : ℕ} {F G : Feed} (e : Nearby b F G)
    (x : ℕ) : p.clipped b F x = p.clipped b G x := by
  induction p generalizing F G x with
  | input | lit => rfl
  | binary _ _ _ h j => rw [Term.clipped, Term.clipped, h e, j e]
  | zero _ _ _ h j k => rw [Term.clipped, Term.clipped, h e, j e, k e]
  | bind _ _ h j => rw [Term.clipped, Term.clipped, h e, j e]
  | loop _ _ _ h j k =>
    rw [Term.clipped, Term.clipped, h e, j e]
    exact congrArg (fun s => walk _ s _) (funext fun i => funext fun z => k e _)
  | ask u h =>
    rw [Term.clipped, Term.clipped, e 0 _ (u.clipped_le b F x), h e]
  | outer _ h => exact h (fun j => e (j+1)) x
  | table _ _ _ h j k =>
    rw [Term.clipped, Term.clipped, h e, j e]
    refine pages_agree (b := b) _ _ ?_ _ _
    exact fun _ _ r _ _ => k (e.push r) _

end WilliamsSSE.Paper.Machine
end
