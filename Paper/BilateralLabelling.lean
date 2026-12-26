import Paper.BilateralChain

/-!
# Arbitrary choices of the half-edge labels in a bipartite code
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy
open WilliamsSSE.Periods
open WilliamsSSE.Signed (Mat)
open scoped Classical Fin.CommRing Fin.NatCast
variable {m n d : ℕ} [NeZero d] {A : Mat m m} {B : Mat n n}
  {P : Mat m n} {Q : Mat n m}

def halves (p : Packing A P Q) (e : Arcs A) : PairArc P Q :=
  let z := p e.1 e.2.1 e.2.2
  ⟨(⟨e.1,z.1,z.2.1⟩,⟨z.1,e.2.1,z.2.2⟩),rfl⟩

def assemble (p : Packing A P Q) (z : PairArc P Q) : Arcs A := by
  obtain ⟨⟨⟨i,k,a⟩,⟨l,j,b⟩⟩,h⟩ := z
  change k = l at h
  subst l
  exact ⟨i,j,(p i j).symm ⟨k,a,b⟩⟩

def labelling (p : Packing A P Q) : Arcs A ≃ PairArc P Q where
  toFun := halves p
  invFun := assemble p
  left_inv := by
    rintro ⟨i,j,k⟩
    exact congrArg (fun v => (⟨i,j,v⟩ : Arcs A)) ((p i j).symm_apply_apply k)
  right_inv := by
    rintro ⟨⟨⟨i,k,a⟩,⟨l,j,b⟩⟩,h⟩
    change k = l at h
    subst l
    exact congrArg (fun z : Parts P Q i j =>
      (⟨(⟨i,z.1,z.2.1⟩,⟨z.1,j,z.2.2⟩),rfl⟩ : PairArc P Q))
      ((p i j).apply_symm_apply ⟨k,a,b⟩)

def localName {G H : Graph} (e : G.V ≃ H.V)
    (h : ∀ i j, G.edge i j ↔ H.edge (e i) (e j)) : Code G H where
  e := {
    toFun x := ⟨fun j => e (x.val j),fun j => (h _ _).mp (x.property j)⟩
    invFun y := ⟨fun j => e.symm (y.val j),fun j => (h _ _).mpr
      (by rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]; exact y.property j)⟩
    left_inv x := Subtype.ext (funext fun j => e.symm_apply_apply (x.val j))
    right_inv y := Subtype.ext (funext fun j => e.apply_symm_apply (y.val j)) }
  time _ _ := rfl

def halvesCode (p : Packing A P Q) : Code (edgeGraph A) (twoStep P Q) :=
  localName (labelling p) (fun _ _ => Iff.rfl)

theorem halves_local (p : Packing A P Q) : (halvesCode p).Reads 0 0 :=
  fun _ _ w => congrArg (labelling p) w.zero

theorem assemble_local (p : Packing A P Q) : (halvesCode p).inv.Reads 0 0 :=
  fun _ _ w => congrArg (labelling p).symm w.zero

end WilliamsSSE.Paper.Conjugacy
end
