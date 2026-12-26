import Paper.AddressGraph

/-! # All edge tests use the clock only modulo the small determinant -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Address
variable {q k m n N s : ℕ} {α : Type}
open Matrix Forms
variable {X Y : Tuple (Option (Fin s)) n} {A B : Forms.Square n}
open Search
variable {d δ : ℕ} {w : Option (Fin s) → ℤ} {P Q : Local.Mat n}

variable {v : Option (Fin s) → ℤ}

def reduce (d : ℕ) (w : Option (Fin s) → ℤ) := fun i => w i % (d:ℤ)

theorem residue (h : δ=1 ∨ δ=d) (w : Option (Fin s) → ℤ) :
    ∃ v : Option (Fin s) → ℤ, ∀ i, w i = reduce d w i + (δ:ℤ)*v i := by
  rcases h with rfl|rfl
  · exact ⟨fun i => w i - reduce d w i,by intro i;rw [Nat.cast_one,one_mul,add_sub_cancel]⟩
  exact ⟨fun i => w i / (δ:ℤ),fun i => (Int.emod_add_mul_ediv ..).symm⟩

theorem clock (h : δ=1 ∨ δ=d) (w : Option (Fin s) → ℤ)
    (X : Tuple (Option (Fin s)) n) (A : Forms.Square n) :
    Local.Divides δ (A * Local.value (reduce d w) X) ↔ Local.Divides δ (A * Local.value w X) := by
  obtain ⟨v,b⟩ := residue h w
  have p : Local.value w X = Local.value (reduce d w) X + (δ:ℤ) • Local.value v X := by
    rw [Local.value,Local.value,Local.value,Finset.smul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [b i,add_smul,mul_smul]
  rw [p,Matrix.mul_add,Matrix.mul_smul]
  constructor
  · rintro ⟨B,e⟩
    exact ⟨B+A*Local.value v X,by rw [smul_add,e]⟩
  rintro ⟨B,e⟩
  exact ⟨B-A*Local.value v X,by rw [smul_sub,← e,add_sub_cancel_right]⟩

theorem direct_iff :
    Local.Direct (reduce d w) d N δ X Y A B ↔ Local.Direct w d N δ X Y A B := by
  constructor
  · rintro ⟨p,q,a,b,c,g,e,h,j,u⟩
    exact ⟨p,q,a,b,c,g,e,h,j,(clock q _ _ _).mp u⟩
  rintro ⟨p,q,a,b,c,g,e,h,j,u⟩
  exact ⟨p,q,a,b,c,g,e,h,j,(clock q _ _ _).mpr u⟩

theorem graph_reduce (w : Option (Fin s) → ℤ) (d n N : ℕ) :
    graph (reduce d w) d n N = graph w d n N := by
  funext i j
  apply Bool.eq_iff_iff.mpr
  have h (X Y : Forms.Tuple (Option (Fin s)) n) :
      edge (reduce d w) d N X Y = edge w d N X Y := by
    apply Bool.eq_iff_iff.mpr
    simp only [edge,someVertex_iff,accepts,Bool.or_eq_true]
    have z (a b : Label n N) (δ : ℕ) (p : δ=1 ∨ δ=d) :
        Local.test (reduce d w) δ (candidate X Y a b) = true ↔
        Local.test w δ (candidate X Y a b) = true := by
      simp only [Local.test,decide_eq_true_eq,← Local.divides,clock p]
    simp only [z _ _ _ (Or.inl rfl),z _ _ _ (Or.inr rfl)]
  simp only [graph,h]

end WilliamsSSE.Paper.Address
