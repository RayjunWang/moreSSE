import Paper.JointGrades

/-! # Independent marks on the diagonal give independent marks on the original source -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Joint
open Williams Williams.Components Williams.Action Matrix

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {g : I → ℕ} {h : J → ℕ} {d : K → ℕ} {n m l k : ℕ}
  {A P : Matrix I I ℕ} {B Q : Matrix J J ℕ} {C : Matrix K K ℕ}
  {H U : Matrix I J ℕ} {V Y : Matrix J I ℕ}
  {R : Matrix J K ℕ} {S : Matrix K J ℕ}
open Actions
variable {E F : Type}

def tag (g : I → ℕ) (x : Mark (onLevel g g A)) : x.target → ℕ :=
  advance g x.U

theorem aligned_tag (x : Mark (onLevel g g A)) :
    Aligned (tag g x) (tag g x) x.B ∧
      Aligned g (tag g x) x.U ∧ Aligned (tag g x) g x.V := by
  obtain ⟨a,b⟩ := x.lag.align x.live on_aligned
  refine ⟨?_,a,b⟩
  intro i j t
  obtain ⟨k,s⟩ := x.lag.column x.live i
  have w := through s t
  rw [← x.lag.left] at w
  exact (a _ _ s).symm.trans ((on_aligned.mul a) _ _ w)

def Independent (p : E → Mark A) := ∀ i j, Same (p i) (p j) → i=j

theorem extend_all [Finite E] (a : Filtered g g A) (r : Recurrent A)
    (p : E → Mark (onLevel g g A)) (w : Independent p) :
    ∃ q : E → Mark A, Independent q := by
  let _ := Fintype.ofFinite E
  let m := ∑ i, (p i).n
  have b (i : E) : (p i).n ≤ m :=
    Finset.single_le_sum (f:=fun j => (p j).n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  obtain ⟨C,⟨F,G,l,_,_,wf,wg,_,_,u,v⟩,c,_,_,lift⟩ := simultaneous a r m
  have s : Lag A C F G l := ⟨wf.comm,wg.comm,u,v⟩
  have each (i : E) := lift (b i) (p i).live (p i).lag (aligned_tag (p i)).1
    (aligned_tag (p i)).2.1 (aligned_tag (p i)).2.2
  choose B W h f t y e z using each
  refine ⟨fun i => pre s (tagged (t i) (h i)),fun i j d => ?_⟩
  apply w i j
  have x := (same_pre s _ _).mp d
  have l := (aligned_tag (p j)).2.1
  have u := (aligned_tag (p i)).2.1
  have b := by_levels (compose (h i).flip (h j)) (f i) (f j) ((y i).mul l.filtered)
    ((y j).mul u.filtered) (t i) (t j) x
  rw [on_mul (y i) l.filtered,fixed l,z,e,e] at b
  exact b

end WilliamsSSE.Paper.Joint
end
