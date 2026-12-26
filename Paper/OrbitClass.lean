import Paper.OrbitPaths

/-! # A return length need not be a least period -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Matrix Finset
variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℕ} {i j k : I}
  {m n p q d a b r t N : ℕ}

abbrev ClassAt (A : Matrix I I ℕ) (i : I) := {j : I // Path A i j ∧ Path A j i}

def anchor (A : Matrix I I ℕ) (i : I) : ClassAt A i :=
  ⟨i,Path.self _ _,Path.self _ _⟩

instance classInhabited (A : Matrix I I ℕ) (i : I) : Inhabited (ClassAt A i) :=
  ⟨anchor A i⟩

def inside (A : Matrix I I ℕ) (i : I) : Matrix (ClassAt A i) (ClassAt A i) ℕ :=
  A.submatrix Subtype.val Subtype.val

theorem class_card (A : Matrix I I ℕ) (i : I) :
    Fintype.card (ClassAt A i) ≤ Fintype.card I :=
  Fintype.card_le_of_injective Subtype.val Subtype.val_injective

theorem Path.to_original (h : Path (A^p) i j) : Path A i j := by
  obtain ⟨m,w⟩ := h
  rw [← pow_mul] at w
  exact path w

theorem Path.back (g : 0 < p) (h : Path (A^p) i j) (t : Path A j i) :
    Path (A^p) j i := by
  obtain ⟨m,v⟩ := h
  obtain ⟨n,u⟩ := t
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero g.ne'
  rw [← pow_mul] at v
  have e := Williams.Components.path_join u v
  have w := Williams.Components.path_join (Williams.Components.loop_repeat e p) u
  apply path (n:=n.val+m.val*p)
  rw [← pow_mul,show (p+1)*(n.val+m.val*p)=(n.val+(p+1)*m.val)*p+n.val by ring]
  exact w

theorem class_edge (g : 0 < p) {x : ClassAt (A^p) i} (h : (A^p) x.val j ≠ 0)
    (w : ¬(Path (A^p) i j ∧ Path (A^p) j i)) : depth A j < depth A i := by
  have f := x.property.1.chain (Path.edge h)
  exact f.to_original.lower (fun t => w ⟨f,Path.back g f t⟩)

end WilliamsSSE.Paper.Orbit
end
