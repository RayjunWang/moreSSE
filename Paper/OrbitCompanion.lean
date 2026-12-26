import Paper.OrbitAdjugate

/-! # Shifting an arbitrary solution from a leading Hankel matrix -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Finset
variable {l r : List ℂ} {a b : ℂ} {x y : Seq} {i j k n m d N R : ℕ}
  {A B C D K α : ℝ}

open Matrix
variable {c v u : Col k}
open Filter Topology
abbrev Sq (k : ℕ) := Matrix (Fin k) (Fin k) ℂ
variable {T U X Y : Sq k}

def slice (x : Seq) (k m : ℕ) : Col k := fun i => x (m+i.val)

def companion (x : Seq) (k : ℕ) := hankel (fun i => x (1+i)) k * (hankel x k)⁻¹

def coordinates (x : Seq) (v : Col k) := (hankel x k)⁻¹ *ᵥ v

theorem Least.window (p : Least x c) (v : Col k) :
    init (combo x (coordinates x v)) k = v := by
  change hankel x k *ᵥ (hankel x k)⁻¹ *ᵥ v = _
  rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr p.det),one_mulVec]

theorem Least.represents (p : Least x c) (q : Recurs y c) :
    combo x (coordinates x (init y k)) = y := by
  refine (p.recurrence.combine _).unique q ?_
  intro i h
  exact congrFun (p.window (init y k)) ⟨i,h⟩

theorem Recurs.offset (p : Recurs y c) (m : ℕ) : Recurs (fun i => y (m+i)) c := by
  intro i
  simp only [combo,← add_assoc]
  exact p _

theorem Least.advance (p : Least x c) (q : Recurs y c) (m : ℕ) :
    companion x k *ᵥ slice y k m = slice y k (m+1) := by
  rw [companion,← mulVec_mulVec]
  funext i
  have t := congrFun (p.represents (q.offset m)) (1+i.val)
  change combo x (coordinates x (slice y k m)) (1+i.val) = y (m+(1+i.val)) at t
  rw [← add_assoc] at t
  rw [← show y (m+1+i.val) = slice y k (m+1) i by rfl,← t]
  rw [hankel_vec,combo,combo]
  exact sum_congr rfl (fun j _ => by simp only [add_assoc,coordinates])

theorem slice_init (x : Seq) (k : ℕ) : slice x k 0 = init x k := by
  funext i
  simp only [slice,init,zero_add]

theorem Least.iterate (p : Least x c) (q : Recurs y c) (m : ℕ) :
    (companion x k)^m *ᵥ init y k = slice y k m := by
  induction m with
  | zero => simp [slice_init]
  | succ m ih => rw [pow_succ',← mulVec_mulVec,ih,p.advance q]

theorem Least.eigen (p : Least x c) (q : Recurs (geometric a) c) :
    companion x k *ᵥ init (geometric a) k = a • init (geometric a) k := by
  have t := p.advance q 0
  rw [slice_init] at t
  rw [t]
  funext i
  simp only [slice,zero_add,init,geometric,pow_add,pow_one,Pi.smul_apply,smul_eq_mul]

end WilliamsSSE.Paper.Orbit
end
