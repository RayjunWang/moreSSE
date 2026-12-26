import Paper.WindowMiddle

/-! # The two-step adjacency entries are the required overlap indicators -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Windows
open Williams Williams.Restriction Williams.Restriction.Windows
open scoped Classical

variable {α : Type} {ok : α → α → Prop} {start finish : α → Prop}
  {word : ℕ → ℕ → α} {D U E V : List ℕ} {m n s H d i j : ℕ}

variable {β : Type} [CommRing β] {t : ℕ} {f g : ℕ → α}

theorem count_middle (c : Catalogue ok start m H word D U) (nd : (D ++ U).Nodup)
    (fok : Valid ok n f) (gok : Valid ok n g) (b : start (f s))
    (len : s+t < n) (total : m+s = n+t)
    (x y : ℕ → β)
    (u : ∀ i ∈ D ++ U, x i = if Link s n f (word i) then 1 else 0)
    (v : ∀ i ∈ D ++ U, y i = if Link t m (word i) g then 1 else 0) :
    dot (D ++ U) x y = if Link (s+t) n f g then 1 else 0 := by
  rw [dot, ← List.sum_toFinset _ nd]
  by_cases p : Link (s+t) n f g
  · rw [if_pos p]
    obtain ⟨i,⟨hi,h₁,h₂⟩,uniq⟩ := (middle c fok gok b len total).mp p
    rw [Finset.sum_eq_single_of_mem i (List.mem_toFinset.mpr hi)]
    · rw [u i hi,v i hi,if_pos h₁,if_pos h₂,one_mul]
    intro z hz ne
    have m := List.mem_toFinset.mp hz
    rw [u z m,v z m]
    by_cases a : Link s n f (word z)
    · rw [if_pos a,if_neg (fun q => ne (uniq z ⟨m,a,q⟩)),mul_zero]
    rw [if_neg a,zero_mul]
  rw [if_neg p]
  apply Finset.sum_eq_zero
  intro i hi
  have k := List.mem_toFinset.mp hi
  rw [u i k,v i k]
  by_cases a : Link s n f (word i)
  · rw [if_pos a,if_neg (fun q => p (join_link total a q)),mul_zero]
  rw [if_neg a,zero_mul]

theorem left_entry (p : Pair ok start finish s n m H)
    (hi : i ∈ p.D ++ p.U) (hj : j ∈ p.E ++ p.V) :
    (p.graph.count i j : β) = if Link s n (p.word i) (p.word j) then 1 else 0 := by
  rw [Network.count,Pair.graph,out (List.nodup_append'.mp p.unique).2.2 hi hj]
  split <;> simp

theorem right_entry (p : Pair ok start finish s n m H)
    (hi : i ∈ p.E ++ p.V) (hj : j ∈ p.D ++ p.U) :
    (p.graph.count i j : β) = if Link 1 m (p.word i) (p.word j) then 1 else 0 := by
  rw [Network.count,Pair.graph,back (List.nodup_append'.mp p.unique).2.2 hi hj]
  split <;> simp

def adjacency (t : β) (n q : ℕ) (word : ℕ → ℕ → α) : Table β :=
  fun i j => if Link q n (word i) (word j) then -t else 0

end WilliamsSSE.Paper.Windows
end
