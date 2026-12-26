import Paper.SearchTime
import Paper.Streaming

/-!
# Membership and compression of finite character values

Cayley reachability gives a second implementation of the subgroup test.
The input is a numbering of group elements, not a table of all edges.
-/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Growth
open Search Relation
variable {G : Type*} [AddGroup G] [DecidableEq G] {v : ℕ}

def graph (q : Fin v ≃ G) (s : List G) : Graph v :=
  fun i j => s.any fun z => decide (q i + z = q j ∨ q i + -z = q j)

theorem graph_iff (q : Fin v ≃ G) (s : List G) (i j : Fin v) :
    edges (graph q s) i j ↔ ∃ z ∈ s, q i + z = q j ∨ q i + -z = q j := by
  simp [edges,graph]

def can (q : Fin v ≃ G) (s : List G) (x y : G) :=
  ReflTransGen (edges (graph q s)) (q.symm x) (q.symm y)

theorem forward (q : Fin v ≃ G) (s : List G) {x : G} (h : x ∈ generated s) (a : G) :
    can q s a (a+x) ∧ can q s a (a + -x) := by
  induction h using AddSubgroup.closure_induction generalizing a with
  | mem x hx =>
    constructor
    · exact .single ((graph_iff ..).mpr ⟨x,hx,.inl (by simp)⟩)
    · exact .single ((graph_iff ..).mpr ⟨x,hx,.inr (by simp)⟩)
  | zero => simp [can,ReflTransGen.refl]
  | add x y _ _ hx hy =>
    rw [neg_add_rev,← add_assoc,← add_assoc]
    exact ⟨(hx a).1.trans (hy _).1,(hy a).2.trans (hx _).2⟩
  | neg x _ hx => rw [neg_neg]; exact (hx a).symm

theorem backward (q : Fin v ≃ G) (s : List G) {i j : Fin v}
    (e : ReflTransGen (edges (graph q s)) i j) (h : q i ∈ generated s) :
    q j ∈ generated s := by
  induction e with
  | refl => exact h
  | tail _ w ih =>
    obtain ⟨z,hz,u|u⟩ := (graph_iff ..).mp w
    · rw [← u]
      exact (generated s).add_mem ih (included hz)
    · rw [← u]
      exact (generated s).add_mem ih ((generated s).neg_mem (included hz))

def test (q : Fin v ≃ G) (s : List G) (x : G) : Bool :=
  reachable (graph q s) (q.symm 0) (q.symm x)

theorem accurate (q : Fin v ≃ G) : Accurate (test q) := by
  intro s x
  rw [test,reachable_iff]
  constructor
  · intro h
    have v := backward q s h (by simp)
    simpa using v
  · intro h
    simpa [can] using (forward q s h 0).1

theorem short [Finite G] (q : Fin v ≃ G) (s : List G) {k : ℕ} (g : v ≤ 2^k) :
    let u := keep (test q) [] s
    generated u = generated s ∧ u.length ≤ k ∧
    ∀ x, test q u x = true ↔ x ∈ generated s := by
  have hg : Nat.card G ≤ 2^k := by rw [← Nat.card_congr q,Nat.card_fin]; exact g
  obtain ⟨a,b⟩ := streaming _ (accurate q) s hg
  exact ⟨a,b,fun x => by rw [accurate q _ x,a]⟩

end WilliamsSSE.Paper.Growth
