import Paper.LocalArrow

/-! # An inclusion edge checked modulo just one integer -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Local
open Matrix Module WilliamsSSE.Lattice Forms
variable {ι : Type} {n K N H R d δ k : ℕ}
  {X Y Z : Tuple ι n} {w : ι → ℤ} {A B : Forms.Square n}
variable {P Q U W : Mat n}
variable [Fintype ι]

def divide (δ : ℕ) (B : Forms.Square n) := (δ:ℚ)⁻¹ • rational n B

def Divides (δ : ℕ) (A : Forms.Square n) := ∃ B : Forms.Square n, A=(δ:ℤ) • B

omit [Fintype ι] in
theorem divides : Divides δ A ↔ ∀ i j, (δ:ℤ) ∣ A i j := by
  constructor
  · rintro ⟨B,rfl⟩ i j
    exact ⟨B i j,rfl⟩
  · intro h
    choose B u using h
    exact ⟨Matrix.of B,Matrix.ext fun i j => u i j⟩

structure Direct (w : ι → ℤ) (d N δ : ℕ) (X Y : Tuple ι n) (A B : Forms.Square n) : Prop where
  size : 0 < δ
  allowed : δ=1 ∨ δ=d
  src : Vertex N X
  dst : Vertex N Y
  small : Within N A
  back : Within N B
  left : A*B=(δ:ℤ) • 1
  right : B*A=(δ:ℤ) • 1
  law : ∀ i, X i*A=A*Y i
  clears : Divides δ (B * value w X)

theorem scaled (A : Forms.Square n) (d : ℕ) : rational n ((d:ℤ) • A) = (d:ℚ) • rational n A := by
  rw [map_zsmul,← Int.cast_smul_eq_zsmul ℚ,Int.cast_natCast]

theorem Direct.arrow (e : Direct w d N δ X Y A B) :
    Arrow X Y (rational n A) (divide δ B) := by
  have g : (δ:ℚ) ≠ 0 := by exact_mod_cast e.size.ne'
  refine ⟨?_,?_,fun i => by rw [← map_mul,e.law,map_mul]⟩
  · rw [divide,Matrix.mul_smul,← map_mul,e.left,scaled,map_one,inv_smul_smul₀ g]
  rw [divide,Matrix.smul_mul,← map_mul,e.right,scaled,map_one,inv_smul_smul₀ g]

theorem Direct.iso (e : Direct w d N δ X Y A B) :
    Iso w X Y (rational n A) (divide δ B) := by
  refine ⟨e.arrow,whole ⟨A,rfl⟩ _ _,1,?_⟩
  obtain ⟨C,h⟩ := e.clears
  have g : (δ:ℚ) ≠ 0 := by exact_mod_cast e.size.ne'
  refine ⟨C,?_⟩
  rw [pow_one,e.arrow.symm.time,divide,clock,Matrix.smul_mul,← map_mul,h,scaled,inv_smul_smul₀ g]

theorem direct_one (w : ι → ℤ) (d : ℕ) (e : Forms.Edge N X Y A B) :
    Direct w d N 1 X Y A B :=
  ⟨by decide,.inl rfl,e.src,e.dst,e.small,e.back,by simpa using e.left,by simpa using e.right,
    e.law,⟨B * value w X,by simp⟩⟩

def Directs (w : ι → ℤ) (d N : ℕ) (X Y : Tuple ι n) (P Q : Mat n) :=
  ∃ δ A B, Direct w d N δ X Y A B ∧ rational n A=P ∧ divide δ B=Q

def Adj (w : ι → ℤ) (d N : ℕ) (X Y : Tuple ι n) (P Q : Mat n) :=
  Directs w d N X Y P Q ∨ Directs w d N Y X Q P

theorem Directs.iso (e : Directs w d N X Y P Q) : Iso w X Y P Q := by
  obtain ⟨_,_,_,a,rfl,rfl⟩ := e
  exact a.iso

theorem Adj.iso (e : Adj w d N X Y P Q) : Iso w X Y P Q :=
  e.elim Directs.iso (fun h => h.iso.symm)

end WilliamsSSE.Paper.Local
end
