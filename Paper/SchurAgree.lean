import Paper.SchurBlock

/-! # Dependence only on the active square -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.SchurLift
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open TriangleSymbol
variable {R : Type} [CommRing R] {i j p q k N : ℕ} {l t : List ℕ}
open Scan Layers
variable {M B : Table (RingAt N)} {h : 0 < N}

theorem compatible (e : Agree M B (p::l)) :
    Agree (eliminate M p) (eliminate B p) l := by
  intro i u j v
  simp only [eliminate,left,e i (by simp [u]) j (by simp [v]),
    e i (by simp [u]) p (by simp),e p (by simp) j (by simp [v]),e p (by simp) p (by simp)]

theorem congruent (e : Agree M B l) : lift k l M=lift k l B := by
  induction l generalizing M B with
  | nil => rfl
  | cons p l ih =>
    have w := e p (by simp) p (by simp)
    have x : (family _).col p (left M p) l=(family _).col p (left B p) l := by
      apply Roots.col_congr
      intro i u
      rw [left,left,w,e i (by simp [u]) p (by simp)]
    have y : (family _).row p (right M p) l=(family _).row p (right B p) l := by
      apply congrArg Inv.inv
      apply Roots.col_congr
      intro i u
      rw [right,right,w,e p (by simp) i (by simp [u])]
    rw [lift,lift,x,y,ih (compatible e),diagWord,diagWord,w]

def relation (A : Table R) : Table R :=
  fun i j => (if i=j then 1 else 0)+A i j

def ordinary (k : ℕ) (l : List ℕ) (M : Table (RingAt N)) := lift k l (relation M)

theorem ordinary_congr (e : Agree M B l) : ordinary k l M=ordinary k l B :=
  congruent (fun i hi j hj => by rw [relation,relation,e i hi j hj])

theorem trivial_pivot (h : 0 < N) (g : M p p=0) :
    relation M p p=1 ∧ recip (relation M p p)=1 := by
  simp [relation,g,recip_one h]

theorem first_schur (h : 0 < N) (g : M p p=0) (w : p ∉ l) :
    Agree (eliminate (relation M) p) (relation (hit M p)) l := by
  intro i hi j hj
  have ip : i ≠ p := fun e => w (e ▸ hi)
  have pj : p ≠ j := fun e => w (e ▸ hj)
  rw [eliminate,left,(trivial_pivot h g).2,mul_one]
  simp only [relation,if_neg ip,if_neg pj,zero_add,hit,add_sub_assoc]

end WilliamsSSE.Paper.SchurLift
end
