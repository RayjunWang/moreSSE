import Paper.LocalDirect

/-! # Exact products on paths of inclusion and basis changes -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Local
open Matrix Module WilliamsSSE.Lattice Forms
variable {ι : Type} {n K N H R d δ k : ℕ}
  {X Y Z : Tuple ι n} {w : ι → ℤ} {A B : Forms.Square n}
variable {P Q U W : Mat n}
variable [Fintype ι]

inductive Travel (w : ι → ℤ) (d N : ℕ) :
    Tuple ι n → Tuple ι n → Mat n → Mat n → Prop where
  | edge {X Y : Tuple ι n} {P Q : Mat n} (e : Adj w d N X Y P Q) : Travel w d N X Y P Q
  | join {X Y Z : Tuple ι n} {P Q U W : Mat n}
      (e : Travel w d N X Y P Q) (v : Travel w d N Y Z U W) :
      Travel w d N X Z (P*U) (W*Q)

theorem Travel.iso (e : Travel w d N X Y P Q) : Iso w X Y P Q := by
  induction e with
  | edge a => exact a.iso
  | join _ _ i j => exact i.trans j

theorem Travel.symm (e : Travel w d N X Y P Q) : Travel w d N Y X Q P := by
  induction e with
  | edge a => exact .edge (Or.symm a)
  | join _ _ i j => exact j.join i

omit [Fintype ι] in
theorem within (l : H ≤ N) (h : Within H A) : Within N A :=
  fun i j => (h i j).trans (by exact_mod_cast l)

omit [Fintype ι] in
theorem vertex (l : H ≤ N) (h : Vertex H X) : Vertex N X :=
  fun i => within l (h i)

theorem Direct.mono (l : H ≤ N) (h : Direct w d H δ X Y A B) :
    Direct w d N δ X Y A B :=
  ⟨h.size,h.allowed,vertex l h.src,vertex l h.dst,within l h.small,within l h.back,
    h.left,h.right,h.law,h.clears⟩

theorem travel (l : H ≤ N) (h : Direct w d H δ X Y A B) :
    Travel w d N X Y (rational n A) (divide δ B) :=
  .edge (.inl ⟨δ,A,B,h.mono l,rfl,rfl⟩)

theorem ordinary (w : ι → ℤ) (d : ℕ) (l : H ≤ N) (h : Forms.Walk H X Y A B) :
    Travel w d N X Y (rational n A) (rational n B) := by
  induction h with
  | sing h =>
    simpa only [divide,Nat.cast_one,inv_one,one_smul] using travel l (direct_one w d h)
  | join _ _ i j =>
    rw [map_mul,map_mul]
    exact i.join j

end WilliamsSSE.Paper.Local
end
