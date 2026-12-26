import Paper.AddressBox
import Paper.LocalTest

/-! # Access to edges by two label counters and a choice of denominator -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Address
variable {q k m n N s : ℕ} {α : Type}
open Matrix Forms
variable {X Y : Tuple (Option (Fin s)) n} {A B : Forms.Square n}
open Search
variable {d δ : ℕ} {w : Option (Fin s) → ℤ} {P Q : Local.Mat n}

def candidate (X Y : Tuple (Option (Fin s)) n) (a b : Label n N) : Labeled s n :=
  ⟨X,Y,matrix a,matrix b⟩

def accepts (w : Option (Fin s) → ℤ) (d : ℕ) (X Y : Tuple (Option (Fin s)) n)
    (a b : Label n N) : Bool :=
  Local.test w 1 (candidate X Y a b) || Local.test w d (candidate X Y a b)

def edge (w : Option (Fin s) → ℤ) (d N : ℕ) (X Y : Tuple (Option (Fin s)) n) : Bool :=
  someVertex fun (a : Label n N) => someVertex (accepts w d X Y a)

theorem accept_iff (x : Vertex N X) (y : Vertex N Y) (a b : Label n N) :
    accepts w d X Y a b = true ↔ ∃ δ, Local.Direct w d N δ X Y (matrix a) (matrix b) := by
  have z : candidate X Y a b ∈ raw s n N := raw_mem.mpr ⟨x,y,small a,small b⟩
  rw [accepts,Bool.or_eq_true]
  constructor
  · rintro (p|p)
    · exact ⟨1,Local.test_iff.mp ⟨by simp,z,p⟩⟩
    exact ⟨d,Local.test_iff.mp ⟨by simp,z,p⟩⟩
  · rintro ⟨δ,h⟩
    have v := (Local.test_iff (e:=candidate X Y a b)).mpr h
    rcases h.allowed with rfl|rfl
    · exact .inl v.2.2
    exact .inr v.2.2

theorem edge_iff (x : Vertex N X) (y : Vertex N Y) :
    edge w d N X Y = true ↔ ∃ P Q, Local.Directs w d N X Y P Q := by
  simp only [edge,someVertex_iff,accept_iff x y]
  constructor
  · rintro ⟨a,b,δ,p⟩
    exact ⟨_,_,δ,_,_,p,rfl,rfl⟩
  · rintro ⟨P,Q,δ,A,B,h,_⟩
    exact ⟨code N A,code N B,δ,by rw [matrix_code h.small,matrix_code h.back];exact h⟩

end WilliamsSSE.Paper.Address
