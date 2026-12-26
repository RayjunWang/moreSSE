import Paper.FormsBasis

/-! # Exact changes of integral coordinates -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Forms
open Module WilliamsSSE.Lattice
variable {V ι : Type} [AddCommGroup V] [Module ℚ V]
  {L : AddSubgroup V} {T : ι → Endo V} {a : Gauge V}
  {C B : ℚ} {H n : ℕ} {b : Basis (Fin n) ℚ V} {i : Fin n}
  {v w : V}
variable {d e : Basis (Fin n) ℚ V} {A U : Matrix (Fin n) (Fin n) ℤ}
  {F G : Endo V}
open Matrix

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℤ
def Keeps (L : AddSubgroup V) (F : Endo V) := ∀ x ∈ L, F x ∈ L
def table (b d : Basis (Fin n) ℚ V) (F : Endo V) : Square n :=
  Matrix.of fun i j => ⌊b.repr (F (d j)) i⌋
def rational (n : ℕ) : Square n →+* Matrix (Fin n) (Fin n) ℚ :=
  (Int.castRingHom ℚ).mapMatrix

theorem rational_apply (A : Square n) (i j : Fin n) : rational n A i j = A i j := rfl

theorem faithful (n : ℕ) : Function.Injective (rational n) := by
  intro A B h
  ext i j
  exact Int.cast_injective (α:=ℚ) (congrFun (congrFun h i) j)

theorem identity (L : AddSubgroup V) : Keeps L 1 := fun _ t => t

theorem represents (x : Integral L b) (y : Integral L d) (h : Keeps L F) :
    rational n (table b d F) = LinearMap.toMatrix d b F := by
  ext i j
  rw [rational_apply,table,of_apply,LinearMap.toMatrix_apply]
  obtain ⟨z,w⟩ := x.2 _ (h _ (y.1 j)) i
  rw [w,Int.floor_intCast]

theorem multiply (x : Integral L b) (y : Integral L d) (z : Integral L e)
    (h : Keeps L F) (q : Keeps L G) : table b d F * table d e G = table b e (F*G) := by
  apply faithful
  rw [map_mul,represents x y h,represents y z q,
    represents x z (show Keeps L (F*G) from fun a u => h _ (q a u))]
  exact (LinearMap.toMatrix_comp e d b F G).symm

theorem same (b : Basis (Fin n) ℚ V) : table b b 1 = 1 := by
  ext i j
  by_cases h : i = j <;> simp [table,one_apply,h]

theorem inverse (x : Integral L b) (y : Integral L d) : table b d 1 * table d b 1 = 1 := by
  rw [multiply x y x (identity _) (identity _),one_mul,same]

def tuple (T : ι → Endo V) (b : Basis (Fin n) ℚ V) (i : ι) := table b b (T i)

theorem equation (h : Model L T) (x : Integral L b) (y : Integral L d) (i : ι) :
    tuple T b i * table b d 1 = table b d 1 * tuple T d i := by
  have u : Keeps L (T i) := h.integral i
  rw [tuple,tuple,multiply x x y u (identity _),multiply x y y (identity _) u,mul_one,one_mul]

end WilliamsSSE.Paper.Forms
end
