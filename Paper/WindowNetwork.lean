import Paper.WindowNames

/-! # The full incidence network, including vertices that are not retained -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Windows
open Williams Williams.Restriction Williams.Restriction.Windows
open scoped Classical

variable {α : Type} {ok : α → α → Prop} {start finish : α → Prop}
  {word : ℕ → ℕ → α} {D U E V : List ℕ} {m n s H d i j : ℕ}

def network (s n m : ℕ) (word : ℕ → ℕ → α) (L R : List ℕ) : Network :=
  fun i j =>
    if i ∈ L ∧ j ∈ R ∧ Link s n (word i) (word j) then [0]
    else if i ∈ R ∧ j ∈ L ∧ Link 1 m (word i) (word j) then [1] else []

variable {L R : List ℕ}

theorem out (g : L.Disjoint R) (hi : i ∈ L) (hj : j ∈ R) :
    network s n m word L R i j = if Link s n (word i) (word j) then [0] else [] := by
  unfold network
  rw [if_neg (show ¬(i ∈ R ∧ j ∈ L ∧ Link 1 m (word i) (word j)) from fun q => g hi q.1)]
  simp [hi,hj]

theorem back (g : L.Disjoint R) (hi : i ∈ R) (hj : j ∈ L) :
    network s n m word L R i j = if Link 1 m (word i) (word j) then [1] else [] := by
  unfold network
  rw [if_neg (fun q => g q.1 hi)]
  simp [hi,hj]

theorem coded (word : ℕ → ℕ → α) (h : ((D ++ U) ++ (E ++ V)).Nodup)
    (f : 0 < s ∨ n < m) (g : m ≤ 1+n) :
    Coded (network s n m word (D ++ U) (E ++ V)) D U E V word s n m := by
  have d := (List.nodup_append'.mp h).2.2
  constructor
  · refine ⟨h,?_,?_,?_,?_⟩
    · intro i hi j hj
      unfold network
      rw [if_neg (fun q => d hj q.2.1),if_neg (fun q => d hi q.1)]
    · intro i hi j hj
      unfold network
      rw [if_neg (fun q => d q.1 hi),if_neg (fun q => d q.2.1 hj)]
    · intro i hi j hj a ha
      rw [out d hi hj] at ha
      split at ha <;> simp_all only [List.mem_singleton,List.not_mem_nil]
    intro i hi j hj a ha
    rw [back d hi hj] at ha
    split at ha <;> simp_all only [List.mem_singleton,List.not_mem_nil]
  · intro i j a ha
    unfold network at ha
    split at ha
    · exact Or.inl (by assumption)
    split at ha
    · exact Or.inr (by assumption)
    exact (List.not_mem_nil ha).elim
  · intro i hi j hj p
    rw [out d (List.mem_append_right _ hi) (List.mem_append_right _ hj),if_pos p]
  · exact f
  exact g

structure Pair (ok : α → α → Prop) (start finish : α → Prop) (s n m H : ℕ) where
  word : ℕ → ℕ → α
  D : List ℕ
  U : List ℕ
  E : List ℕ
  V : List ℕ
  unique : ((D ++ U) ++ (E ++ V)).Nodup
  left : Catalogue ok start n H word D U
  right : Catalogue ok finish m H word E V
  shift : 0 < s ∨ n < m
  size : m ≤ 1+n

def Pair.graph (p : Pair ok start finish s n m H) :=
  network s n m p.word (p.D ++ p.U) (p.E ++ p.V)

theorem Pair.spec (p : Pair ok start finish s n m H) :
    Coded p.graph p.D p.U p.E p.V p.word s n m :=
  coded p.word p.unique p.shift p.size

theorem exists_pair [Fintype α] [Nonempty α] (ok : α → α → Prop) (start finish : α → Prop)
    (hn : 0 < n) (hm : 0 < m) (H : ℕ) (a : 0 < s ∨ n < m) (b : m ≤ 1+n) :
    Nonempty (Pair ok start finish s n m H) := by
  obtain ⟨w,D,U,E,V,g,c,f⟩ := names ok start finish hn hm H
  exact ⟨⟨w,D,U,E,V,g,c,f,a,b⟩⟩

end WilliamsSSE.Paper.Windows
end
