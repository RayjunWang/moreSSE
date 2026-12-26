import Paper.WindowNetwork

/-! # An inserted window is unique, for either orientation of the move -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Windows
open Williams Williams.Restriction Williams.Restriction.Windows
open scoped Classical

variable {α : Type} {ok : α → α → Prop} {start finish : α → Prop}
  {word : ℕ → ℕ → α} {D U E V : List ℕ} {m n s H d i j : ℕ}

variable {t : ℕ} {f g u v : ℕ → α}

def splice (s t : ℕ) (f g : ℕ → α) (k : ℕ) : α :=
  if k < t then f (s+k) else g (k-t)

theorem across (e : Link (s+t) n f g) : Link s n f (splice s t f g) := by
  intro k hk
  rw [splice]
  split
  · rfl
  rename_i h
  rw [← e (k-t) (by omega)]
  congr 1
  omega

theorem across_back : Link t m (splice s t f g) g := by
  intro k _
  rw [splice, if_neg (by omega),Nat.add_sub_cancel_left]

theorem valid_splice (fok : Valid ok n f) (gok : Valid ok n g)
    (len : s+t < n) (total : m+s = n+t) (e : Link (s+t) n f g) :
    Valid ok m (splice s t f g) := by
  intro k hk
  by_cases h : k < t
  · rw [← across e k (by omega), ← across e (k+1) (by omega), ← Nat.add_assoc]
    exact fok (s+k) (by omega)
  rw [splice,splice,if_neg h,if_neg (by omega),show k+1-t=k-t+1 by omega]
  exact gok (k-t) (by omega)

theorem join_link (total : m+s = n+t) (a : Link s n f u) (b : Link t m u g) :
    Link (s+t) n f g := by
  intro k hk
  rw [Nat.add_assoc]
  exact (a (t+k) (by omega)).trans (b k (by omega))

theorem same_middle (len : s+t < n) (a : Link s n f u) (b : Link t m u g)
    (c : Link s n f v) (d : Link t m v g) : Same m u v := by
  intro k hk
  by_cases h : k < t
  · exact (a k (by omega)).symm.trans (c k (by omega))
  have p := (b (k-t) (by omega)).trans (d (k-t) (by omega)).symm
  rwa [show t+(k-t)=k by omega] at p

theorem middle (c : Catalogue ok start m H word D U) (fok : Valid ok n f)
    (gok : Valid ok n g) (b : start (f s)) (len : s+t < n) (total : m+s = n+t) :
    Link (s+t) n f g ↔
      ∃! l, l ∈ D ++ U ∧ Link s n f (word l) ∧ Link t m (word l) g := by
  refine ⟨?_,fun ⟨_,⟨_,a,u⟩,_⟩ => join_link total a u⟩
  intro e
  have q := valid_splice fok gok len total e
  have v : start (splice s t f g 0) := by
    rw [← across e 0 (by omega)]
    exact b
  obtain ⟨l,hl,h⟩ := c.complete _ q v
  have a : Link s n f (word l) := fun i hi =>
    (across e i hi).trans (h i (by omega)).symm
  have y : Link t m (word l) g := fun i hi =>
    (h (t+i) hi).trans (across_back i hi)
  refine ⟨l,⟨hl,a,y⟩,?_⟩
  rintro r ⟨hr,p,z⟩
  exact c.unique r hr l hl (same_middle len p z a y)

end WilliamsSSE.Paper.Windows
end
