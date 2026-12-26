import Paper.CoefficientMultiple

/-! # Support at the leading coefficient -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Coefficients
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
variable {R S T G J : Type} [CommRing R] [CommRing S] [CommRing T] [Group G] [Group J]
variable {t η a b : R} {i j k l p : ℕ} {α : ℕ × ℕ} {m : ℤ}
variable {f : R →+* S} {g : St R →* G} {u v z : St R}
open Layers
variable {N M D q d n j r s : ℕ} {h : 0 < N}
variable {i k : ℕ} {x : RingAt N}
open Residues
variable {v w : SG.Vector N}
open scoped Fin.CommRing Fin.NatCast

def Starts (k : ℕ) (v : SG.Vector N) := ∀ i, i.val < k → v i=0

theorem Starts.full (e : Starts N v) : v=0 := funext fun i => e _ i.isLt

theorem Starts.smul (e : Starts k v) (c : ℕ) : Starts k (c • v) := by
  intro i g
  rw [Pi.smul_apply,e i g,smul_zero]

theorem move (i : Fin N) (v w : SG.Vector N)
    (u : Starts i.val v) (t : Starts i.val w) (e : v i=w i) :
    Starts (i.val+1) (v-w) := by
  intro j l
  rw [Pi.sub_apply,sub_eq_zero]
  by_cases z : i.val=j.val
  · exact (Fin.ext z : i=j) ▸ e
  rw [u j (by omega),t j (by omega)]

def axis (N : ℕ) (i : Fin N) : SG.Vector N := Pi.single i (1:Fin (i.val+1))

theorem axis_here (i : Fin N) : axis N i i=1 := Pi.single_eq_same i _

theorem starts_axis (i : Fin N) : Starts i.val (axis N i) := by
  intro j a
  exact Pi.single_eq_of_ne (show j ≠ i from fun w => by subst j;omega) _

theorem rel_starts (h : 0 < N) (q k : ℕ) :
    Starts k (digit h (relator N q k) (tau N)) := by
  intro i hi
  rw [at_tau,relator,map_mul,map_pow,downgrade_tau,
    pow_eq_zero_of_le hi (tau_nil _),mul_zero,digit_zero]
  rfl

theorem rel_price (h : 0 < N) (q : ℕ) (i : Fin N) :
    digit h (relator N q i.val) (tau N) i = (q : Fin (i.val+1)) := by
  by_cases z : i.val=0
  · obtain ⟨i,w⟩ := i
    dsimp at z
    subst i
    exact Subsingleton.elim (α:=Fin 1) _ _
  rw [at_tau,relator,map_mul,map_pow,downgrade_tau,map_natCast]
  exact Residues.top (Nat.pos_of_ne_zero z) q

end WilliamsSSE.Paper.Coefficients
end
