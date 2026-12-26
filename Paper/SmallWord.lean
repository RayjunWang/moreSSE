import Paper.CollarLabel
import Paper.SmallNames
import Paper.ThetaKills
import Paper.SmallExpansion

/-! # Reading the word at one level below the common congruence -/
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
open Williams.Congruence Filter WilliamsSSE.Delay
open WilliamsSSE.Rotation (ids)
variable {a b : SG.Vector N} {H : ℕ}

def Tagged (V : M2) (a : SG.Vector N) : Prop :=
  ∃ (h : 0 < N) (w : St (RingAt (N+1))), Saturation.Lift ids w V ∧
    (reduce (N+1)).mapMatrix V = 1 ∧
    push (downgrade (Nat.le_succ N)) w = (Layers.encode h a).val

theorem arm_zero (l : (reduce k).mapMatrix V = 1) (i : Fin 2) (j : Unit) :
    reduce k (lastArm V i j)=0 := by
  have t (r : Fin 2) : reduce k (V i r) = (1 : Matrix (Fin 2) (Fin 2) (RingAt k)) i r :=
    congrFun (congrFun l i) r
  rw [lastArm,of_apply,map_sub,map_add,map_one,t,t]
  fin_cases i <;> simp [Matrix.one_apply]

theorem Tagged.det (h : Tagged V a) : V.det = 1 := by
  obtain ⟨_,_,u,_⟩ := h
  exact u.det

theorem Tagged.whole_det (h : Tagged V a) : (whole V).det = 1 := by
  obtain ⟨_,_,u,l,_⟩ := h
  exact (u.cut 2 fresh (arm_zero l)).det

theorem relative_word (h : 0 < N) {w : St (RingAt (N+1))} (u : Saturation.Lift ids w V)
    (l : (reduce (N+1)).mapMatrix V = 1)
    (c : push (downgrade (Nat.le_succ N)) w = (Layers.encode h a).val) :
    Relative (Truncation.aug (Nat.succ_pos _)) w := by
  constructor
  · obtain ⟨v,t,z⟩ := u.word
    have b := t.changed (reduce (N+1)) (Layer.onto _)
    rw [l] at b
    rw [← z]
    exact (b.project_eq (Displays.one ids)).trans (map_one _)
  rw [← aug_downgrade (Nat.le_succ N) h,← push_comp,MonoidHom.comp_apply,c]
  exact (Layers.encode h a).property.2

theorem Tagged.toll (h : Tagged V a) (d : f=1-∑ i, s i)
    (t : Elementary.layer (source s) 0=1) :
    ∀ᶠ H : ℕ in atTop, ∀ {m : ℕ} (o : Fin m ≃ Site H Slot),
      Stack.toll N o (source s) (presentation V s) (names f s) (marking f s V) = a := by
  have y := recorded d h.whole_det
  obtain ⟨n,w,u,l,c⟩ := h
  filter_upwards [Collar.label n (Nat.lt_succ_self N) u (relative_word n u l c)
    (arm_zero l) t (source_model d) y.1 (relation V s) y.2] with H q
  intro m o
  apply (Layers.encode_bijective n).1
  exact Subtype.ext ((q o).trans c)

end WilliamsSSE.Paper.SmallGraphs
end

