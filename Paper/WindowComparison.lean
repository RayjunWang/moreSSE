import Paper.WindowEmpty

/-! # The two alternating presentations of Lemma 4.4 exist with their comparisons -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Windows
open Williams Williams.Restriction Williams.Restriction.Windows
open scoped Classical

variable {α : Type} {ok : α → α → Prop} {start finish : α → Prop}
  {word : ℕ → ℕ → α} {D U E V : List ℕ} {m n s H d i j : ℕ}

variable {R G : Type} [CommRing R] [Group G] {t : R}

def Both (p : Pair ok start finish s n m H) (X : Roots R G) (t : R) :=
  Agree (jump (p.graph.matrix t) (p.E ++ p.V)) (adjacency t n (s+1) p.word) (p.D ++ p.U) ∧
  Agree (jump (p.graph.matrix t) (p.D ++ p.U)) (adjacency t m (1+s) p.word) (p.E ++ p.V) ∧
  ∀ r ∉ (p.D ++ p.U) ++ (p.E ++ p.V), Comparison X p.graph t r p.D p.U p.E p.V

theorem incidence [Fintype α] (ok : α → α → Prop)
    (hd : 0 < d) (long : 3*d+1 ≤ n) (X : Roots R G) (ht : t^d = 0) :
    ∃ p : Pair (edge ok) (starts fun _ => True) (starts fun _ => True) 0 n (n+1) d,
      Both p X t := by
  obtain ⟨p⟩ := exists_pair (edge ok) (starts fun _ => True) (starts fun _ => True)
    (n:=n) (m:=n+1) (s:=0) (by omega) (by omega) d (by omega) (by omega)
  refine ⟨p,p.forward (by omega) (by omega) (fun i h => p.left.begins i h) t,
    p.backward (by omega) (by omega) ?_ t,?_⟩
  · intro i hi
    obtain ⟨_,b,_,e,_⟩ := p.right.valid i hi 0 (by omega)
    exact ⟨b,e,trivial⟩
  intro r hr
  exact incidence_comparison p.spec p.left p.right long X ht hr

theorem alternating [Fintype α] (ok : α → α → Prop) (start : α → Prop)
    (flip : ∀ a b, ok a b → (start a ↔ ¬start b))
    (hd : 0 < d) (long : 3*d+1 ≤ n) (X : Roots R G) (ht : t^d = 0) :
    ∃ p : Pair (edge ok) (starts start) (starts fun a => ¬start a) 1 (2*n) (2*n) (2*d),
      Both p X t := by
  obtain ⟨p⟩ := exists_pair (edge ok) (starts start) (starts fun a => ¬start a)
    (n:=2*n) (m:=2*n) (s:=1) (by omega) (by omega) (2*d) (by omega) (by omega)
  refine ⟨p,p.forward (by omega) (by omega) ?_ t,p.backward (by omega) (by omega) ?_ t,?_⟩
  · intro i hi
    exact (phase flip (p.left.valid i hi 0 (by omega))).mp (p.left.begins i hi)
  · intro i hi
    exact (reverse_phase flip (p.right.valid i hi 0 (by omega))).mp (p.right.begins i hi)
  intro r hr
  exact half_comparison p.spec p.left p.right (fun _ _ h => phase flip h) long X ht hr

end WilliamsSSE.Paper.Windows
end
