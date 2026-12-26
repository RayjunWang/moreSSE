import Paper.JointPrice

/-! # Exact cardinality of the primitive marked fibre -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Joint
open Williams Williams.Components Williams.Action Matrix

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {g : I → ℕ} {h : J → ℕ} {d : K → ℕ} {n m l k : ℕ}
  {A₀ P₀ : Matrix I I ℕ} {B₀ Q₀ : Matrix J J ℕ} {C₀ : Matrix K K ℕ}
  {H U : Matrix I J ℕ} {V Y : Matrix J I ℕ}
  {R : Matrix J K ℕ} {S : Matrix K J ℕ}
open Actions
variable {E F : Type}

open Stationary (Rep Values value action chosen chosen_spec value_of_cost)
open Signed (Mat)
open SG (Tail WordCost)
variable {N : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat l l}

theorem bill_of (N : ℕ) (x : Rep A B) (r : Recurrent B) :
    bill N (tagged r x.lag) = value N (action x) := by
  apply price_equal
  let e := number (tagged r x.lag)
  have h := (Same.self (tagged r x.lag))
  exact (compare_names (V:=x.V) (H':=x.U) e (Equiv.refl _) (Equiv.refl _)).mpr h

def primitive (a : PrimitiveGraph A) (t : Tail A N) : Classifier A (Values A N) where
  pay := bill N
  test := bill_test a t
  onto z := by
    obtain ⟨l,rfl⟩ := QuotientAddGroup.mk_surjective z
    obtain ⟨n,B,x,h,c⟩ := Saturation.saturated a t l
    exact ⟨tagged (live h) x.lag,(bill_of N x (live h)).trans c⟩

def trivial (a : PrimitiveGraph A) (b : m = 1) (z : A = 1) : Classifier A Unit where
  pay _ := ()
  test x y := by
    refine iff_of_true ?_ rfl
    apply (record_test x y).mp
    have r (x : Mark A) : matrix x = 1 :=
      Partners.trivial_target ((record x).lag.primitive
        (Corners.rec_change x.live (number x)) a) (record x).lag b z
    exact SG.trivial_pair (compose (record x).lag.flip (record y).lag) (r x) (r y)
  onto _ := ⟨tagged (live a) (Rep.idRep _).lag,rfl⟩

def rank (A : Mat m m) (N : ℕ) : ℕ := by
  classical
  exact if m = 1 ∧ A = 1 then 1 else (SG.group A N).index

def Count (A : Matrix I I ℕ) (n : ℕ) : Prop := Nonempty (Classifier A (Fin n))

theorem exact_count {A : Matrix I I ℕ} [Finite E] (p : Classifier A E) :
    Count A (Nat.card E) :=
  ⟨p.rename (Finite.equivFin E)⟩

theorem prim_count (a : PrimitiveGraph A) (b : m ≤ k) :
    Count A (rank A (Colours.degree k)) := by
  classical
  unfold rank
  split
  · rename_i h
    simpa using exact_count (trivial a h.1 h.2)
  rename_i h
  have p : Growth.Double A (Growth.horizon k) := (Growth.bounded a b).resolve_left h
  let _ := a.1
  have t : Tail A (Colours.degree k) :=
    fun d _ hd => Growth.exists_period p (Growth.horizon_pos _) d hd.le
  exact exact_count (primitive a t)

end WilliamsSSE.Paper.Joint
end
