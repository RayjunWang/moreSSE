import Paper.BilateralChain

/-!
# A one-step shift as the edge shift of its zero-one matrix
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy.SFT
open scoped Classical

variable {G : Graph}

def adjacent (x : G.X) (i : ℤ) : Arcs G.M :=
  ⟨x.val i,x.val (i+1),⟨0,by simp [Graph.M,mark,x.property i]⟩⟩

theorem edge_holds (a : Arcs G.M) : G.edge a.1 a.2.1 := by
  by_contra h
  have p := a.2.2.isLt
  simp [Graph.M,mark,h] at p

theorem same_arrow {e f : Arcs G.M} (a : e.1 = f.1) (b : e.2.1 = f.2.1) : e = f := by
  obtain ⟨i,j,u⟩ := e
  obtain ⟨k,l,v⟩ := f
  change i = k at a
  change j = l at b
  subst k l
  have h : G.edge i j := edge_holds (G := G) ⟨i,j,u⟩
  have g := u.isLt
  have w := v.isLt
  simp only [Graph.M,Matrix.of_apply,mark,if_pos h] at g w
  exact congrArg (fun t => (⟨i,j,t⟩ : Arcs G.M)) (Fin.ext (by omega))

def source (y : (edgeGraph G.M).X) : G.X :=
  ⟨fun i => (y.val i).1,fun i => by
    change G.edge (y.val i).1 (y.val (i+1)).1
    rw [← show (y.val i).2.1 = (y.val (i+1)).1 from y.property i]
    exact edge_holds (y.val i)⟩

theorem source_adjacent (y : (edgeGraph G.M).X) (i : ℤ) :
    adjacent (source y) i = y.val i := by
  have e : (y.val i).2.1 = (y.val (i+1)).1 := y.property i
  exact same_arrow (G := G) rfl e.symm

def edges (G : Graph) : Code G (edgeGraph G.M) where
  e := {
    toFun x := ⟨adjacent x,fun _ => rfl⟩
    invFun := source
    left_inv x := rfl
    right_inv y := Subtype.ext (funext (source_adjacent y)) }
  time x k := by
    apply Subtype.ext
    funext i
    change adjacent (shift x k) i = adjacent x (k+i)
    exact same_arrow (G := G) rfl (congrArg x.val (add_assoc k i 1).symm)

theorem block_edges (G : Graph) : BlockEquivalent G (edgeGraph G.M) := by
  refine ⟨edges G,⟨0,1,?_⟩,⟨0,0,?_⟩⟩
  · intro x y w
    have h : x.val 0 = y.val 0 := w.zero
    have t : x.val (0+1) = y.val (0+1) := w _ (by omega) (by omega)
    change adjacent x 0 = adjacent y 0
    exact same_arrow (G := G) h t
  exact fun _ _ w => congrArg (fun a : Arcs G.M => a.1) w.zero

end WilliamsSSE.Paper.Conjugacy.SFT
end
