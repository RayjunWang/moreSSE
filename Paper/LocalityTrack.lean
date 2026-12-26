import Paper.ComparisonSelf

/-! # Short closed alternating tracks avoid long upward steps -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Locality
open Williams Williams.StationaryTriangles
open WilliamsSSE.Signed WilliamsSSE.Periods WilliamsSSE.Orders
open WilliamsSSE.Patterns
open WilliamsSSE.LocalTest (reduce modM)
open WilliamsSSE.Calm Matrix
variable {I : Type} {m n N q d : ℕ} [NeZero d] {P : Mat m n} {Q : Mat n m}
  {h : Fin m → ℤ} {f₂ : Fin n → ℤ} {U : Rect m n} {V W : Rect n m} {G : Type} [AddCommGroup G]

/-- The first half of an alternating step preserves height. -/
def Flat (f : I → ℤ) (A : Matrix I I ℤ) : Prop :=
  ∀ i j, A i j ≠ 0 → f i = f j

/-- Only the matrix entries that may participate in a short closed
walk are required to agree. -/
def Near (N : ℕ) (f : I → ℤ) (A B : Matrix I I ℤ) : Prop :=
  ∀ i j, f j < f i + (N:ℤ) → A i j = B i j

theorem Near.symm {f : I → ℤ} {A B : Matrix I I ℤ} (e : Near N f A B) :
    Near N f B A := fun i j u => (e i j u).symm

def RectFlat (h : Fin m → ℤ) (y : Fin n → ℤ) (U : Rect m n) : Prop :=
  ∀ i j, U i j ≠ 0 → h i = y j

def RectWalk (y : Fin n → ℤ) (h : Fin m → ℤ) (V : Rect n m) : Prop :=
  ∀ i j, V i j ≠ 0 → y i ≤ h j + 1

def RectNear (N : ℕ) (y : Fin n → ℤ) (h : Fin m → ℤ) (V W : Rect n m) : Prop :=
  ∀ i j, h j < y i + (N:ℤ) → V i j = W i j

theorem RectNear.symm (e : RectNear N f₂ h V W) :
    RectNear N f₂ h W V := fun i j u => (e i j u).symm

theorem active {i : Fin m} {j : Fin n} {a : ℕ} (t : a < reduce q U i j) : U i j ≠ 0 := by
  intro f
  simp [reduce,modM,f] at t

theorem visible (p : RectFlat h f₂ U) (r : RectWalk f₂ h V) (b : d ≤ N)
    (x : Track d (reduce q U) (reduce q V)) (c : Closed x) (i : Fin d) :
    h (x i).dst < f₂ (x i).mid + (N:ℤ) := by
  let f := fun j => h (x j).dst + 1 - f₂ (x j).mid
  have s : ∀ j, 0 ≤ f j := fun j => sub_nonneg.mpr (r _ _ (active (x j).hb))
  have e := Equiv.sum_comp (Equiv.addRight (1:Fin d)) (fun j => h (x j).src)
  change ∑ j, h (x (j+1)).src = ∑ j, h (x j).src at e
  have u : ∑ j, h (x j).dst = ∑ j, f₂ (x j).mid := by
    unfold Closed at c
    simp only [← c] at e
    exact e.trans (Finset.sum_congr rfl fun j _ => p _ _ (active (x j).ha))
  have y : ∑ j, f j = (d:ℤ) := by
    simp only [f,Finset.sum_sub_distrib,Finset.sum_add_distrib,u,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    ring
  have z := Finset.single_le_sum (f:=f) (fun j _ => s j) (Finset.mem_univ i)
  rw [y] at z
  unfold f at z
  omega

abbrev ClosedTracks (d : ℕ) [NeZero d] (P : Mat m n) (Q : Mat n m) := {x : Track d P Q // Closed x}

theorem edge (e : RectNear N f₂ h V W) {i : Fin n} {j : Fin m} (p : h j < f₂ i + (N:ℤ)) :
    reduce q V i j = reduce q W i j := by simp [reduce,modM,e i j p]

def change (p : RectFlat h f₂ U) (r : RectWalk f₂ h V) (b : d ≤ N) (e : RectNear N f₂ h V W)
    (x : ClosedTracks d (reduce q U) (reduce q V)) :
    ClosedTracks d (reduce q U) (reduce q W) := by
  let y := x.val
  exact ⟨fun i => ⟨(y i).src,(y i).mid,(y i).dst,(y i).a,(y i).b,(y i).ha,
    by rw [← edge e (visible p r b y x.property i)]; exact (y i).hb⟩,x.property⟩

def relabel (p : RectFlat h f₂ U) (r : RectWalk f₂ h V) (s : RectWalk f₂ h W) (b : d ≤ N) (e : RectNear N f₂ h V W) :
    ClosedTracks d (reduce q U) (reduce q V) ≃ ClosedTracks d (reduce q U) (reduce q W) where
  toFun := change p r b e
  invFun := change p s b e.symm
  left_inv _ := rfl
  right_inv _ := rfl

end WilliamsSSE.Paper.Locality
end
