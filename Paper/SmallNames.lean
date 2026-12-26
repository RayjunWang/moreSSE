import Paper.SmallReturn

/-! # Cyclic markings for unequal column weights -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.SmallGraphs
open Williams WilliamsSSE.Bridge Polynomial
open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Symbols
variable {N n j m k : ℕ} {u v z : Z} {R : Type} [CommRing R]
open Factorial
open Williams.PositiveDelay
variable {i d h : ℕ}

open Matrix Williams.StationaryTriangles
variable {M : Type} [AddCommGroup M] [Module Z M]
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {K : Type} [CommSemiring K]
open Williams.Components hiding drop
open Williams.Subdivision
variable {G : ℕ → Matrix I I ℕ}
variable {S : ℕ → Matrix Slot Slot ℕ} {p : ℕ → ℕ} {V : M2} {f : Z} {s : Slot → Z}

def source (s : Slot → Z) : M3 := 1-identical s

def names (f : Z) (s : Slot → Z) : Slot → Renewal.Space f := Renewal.red f ∘ s

theorem relations (g : Slot → M) (i : Slot) :
    Marks.cols g (source s) i = g i - s i • ∑ j, g j := by
  rw [source,Delay.cols_sub,cols_id,Finset.smul_sum]
  rfl

theorem killed (a : f = 1-∑ i, s i) (g : Slot → M) (h : Marks.cols g (source s)=0) :
    f • (∑ i, g i) = 0 ∧ ∀ i, s i • (∑ j, g j) = g i := by
  have t (i : Slot) : s i • (∑ j, g j) = g i :=
    (sub_eq_zero.mp ((relations g i).symm.trans (congrFun h i))).symm
  refine ⟨?_,t⟩
  rw [a,sub_smul,one_smul,Finset.sum_smul,sub_eq_zero]
  exact (Finset.sum_congr rfl (fun i _ => t i)).symm

theorem sum_names (a : f = 1-∑ i, s i) : ∑ i, names f s i = 1 := by
  have t := (congrArg (Renewal.red f) a).symm.trans (Renewal.vanishes f)
  rw [map_sub,map_one,map_sum,sub_eq_zero] at t
  exact t.symm

theorem source_model (a : f = 1-∑ i, s i) : Model (source s) (names f s) := by
  have t := killed a _ (canonical (source s)).kills
  have q : Marks.cols (names f s) (source s) = 0 := by
    funext j
    rw [relations,sum_names a,Renewal.reduce_smul,mul_one,Pi.zero_apply,sub_eq_zero]
    rfl
  apply model_of_inverse _ q
  · obtain ⟨φ,h⟩ := Renewal.extend _ t.1
    exact ⟨φ,fun j => (h _).trans (t.2 j)⟩
  intro z
  obtain ⟨b,rfl⟩ := Renewal.surjective f z
  refine ⟨fun _ => b,?_⟩
  rw [Marks.ev,← Finset.smul_sum,sum_names a,Renewal.reduce_smul,mul_one]

def marking (f : Z) (s : Slot → Z) (V : M2) :=
  Marks.cols (names f s) (whole V).adjugate

theorem relation (V : M2) (s : Slot → Z) : whole V * source s = presentation V s := by
  have b : whole V * identical s = identical s := by
    ext i j
    simp only [identical,Matrix.mul_apply,Matrix.of_apply,← Finset.sum_mul,fixes,one_mul]
  rw [source,Matrix.mul_sub,Matrix.mul_one,b]
  rfl

theorem recorded (a : f = 1-∑ i, s i) (e : (whole V).det = 1) :
    Model (presentation V s) (marking f s V) ∧
    Marks.cols (marking f s V) (whole V) = names f s :=
  Saturation.model_after (source_model a) e (det_one (n:=Slot) (R:=Z))
    ((relation V s).trans (Matrix.mul_one _).symm)

end WilliamsSSE.Paper.SmallGraphs
end

