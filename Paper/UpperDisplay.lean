import Paper.UpperOver

/-! # The rectangular word on the even and odd names -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Upper
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Congruence Williams.Congruence.Slots Williams.Congruence.Character
open Williams.Restriction.Truncation WilliamsSSE.Bridge
open WilliamsSSE.Joint (even odd separate pack slots diagBlock)
variable {R S : Type} [CommRing R] [CommRing S] {i j k l : ℕ}
  {z y u v : St R}
open Matrix Finset
variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] {e : I ↪ ℕ} {d : J ↪ ℕ}
  {A : Matrix I I R} {B : Matrix J J R} {C : Matrix I J R}

theorem crossing (w : Table R) (a b : List ℕ) (h : ∀ i ∈ a, ∃ j, i=even j)
    (g : ∀ i ∈ b, ∃ j, i=odd j) : Cross ((family R).rect w a b) := by
  have col (j : ℕ) (v : Vec R) : Cross ((family R).col (odd j) v a) := by
    clear g
    induction a with
    | nil => exact .one
    | cons x xs ih =>
      obtain ⟨i,rfl⟩ := h x (by simp)
      exact (cross i j (v (even i))).mul (ih (fun k t => h k (List.mem_cons_of_mem _ t)))
  induction b with
  | nil => exact .one
  | cons x xs ih =>
    obtain ⟨i,rfl⟩ := g x (by simp)
    exact (col i _).mul (ih (fun k t => g k (List.mem_cons_of_mem _ t)))

def names (e : I ↪ ℕ) := (univ.toList.map e)

omit [DecidableEq I] in
theorem names_nd (e : I ↪ ℕ) : (names e).Nodup := (Finset.nodup_toList (univ : Finset I)).map e.injective

omit [DecidableEq I] in
theorem names_mem (e : I ↪ ℕ) (i : ℕ) : i ∈ names e ↔ ∃ j, e j=i := by simp [names]

theorem shear (e : I ↪ ℕ) (d : J ↪ ℕ) (C : Matrix I J R) :
    ∃ z : St R, Cross z ∧ Displays (slots e d) z (fromBlocks 1 C 0 1) := by
  let l := e.trans even
  let r := d.trans odd
  let w : Table R := fun i j => fill l (fun p => fill r (C p) j) i
  have a (i : I) : l i ∈ names l := (names_mem l _).mpr ⟨i,rfl⟩
  have b (j : J) : r j ∈ names r := (names_mem r _).mpr ⟨j,rfl⟩
  have t : (names l).Disjoint (names r) := by
    intro i u v
    obtain ⟨j,rfl⟩ := (names_mem l _).mp u
    obtain ⟨k,g⟩ := (names_mem r _).mp v
    exact separate (e j) (d k) g.symm
  let z := (family R).rect w (names l) (names r)
  have proj (f : Vec R) : project z f=Restriction.cross w (names l) (names r) f :=
    rep_iff.mp ((family R).rect_rep w (names_nd l) t) f
  refine ⟨z,crossing w _ _ ?_ ?_,?_⟩
  · intro i h
    obtain ⟨j,rfl⟩ := (names_mem l _).mp h
    exact ⟨e j,rfl⟩
  · intro i h
    obtain ⟨j,rfl⟩ := (names_mem r _).mp h
    exact ⟨d j,rfl⟩
  constructor
  · intro f
    rw [fromBlocks_mulVec,one_mulVec,one_mulVec,zero_mulVec,zero_add]
    funext j
    rcases j with i|j
    · change project z f (l i) = f (l i) + C i ⬝ᵥ (f ∘ r)
      have q : w (l i) = fill r (C i) := funext fun k => fill_named (fun p => fill r (C p) k) l i
      rw [proj,Restriction.cross,if_pos (a i),q,fill_dot (names_nd r) b,add_comm]
    · change project z f (r j) = f (r j)
      rw [proj,Restriction.cross,if_neg (fun x => t x (b j))]
  intro i h f
  rw [proj,Restriction.cross,if_neg]
  intro q
  obtain ⟨j,rfl⟩ := (names_mem l _).mp q
  exact h (.inl j) rfl

end WilliamsSSE.Paper.Upper
end
