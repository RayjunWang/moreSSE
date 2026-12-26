import Paper.SharpSeries

/-! # Separate degree bounds for the full sign and gyration coordinate -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Sharp
open Williams.PositiveDelay WilliamsSSE.Signed WilliamsSSE.Orders WilliamsSSE.Periods
open WilliamsSSE.Patterns WilliamsSSE.Orbits Matrix Finset
open scoped Fin.CommRing Fin.NatCast Classical
variable {m n d : ℕ} {P : Mat m n} {Q : Mat n m}
open WilliamsSSE.LocalTest WilliamsSSE.Differences Williams.StationaryTriangles
open LowPeriods
variable {j L h k : ℕ}

open WilliamsSSE.PositiveRule

theorem edge_sum {G : Type} [AddCommGroup G] {F F' : Value G}
    (x : Edges h F) (y : Edges h F') : Edges h (fun P Q => F P Q + F' P Q) := by
  have plus {f g : ℕ → G} (e : Small h f) (t : Small h g) :
      Small h (fun i => f i + g i) := by
    intro n
    have u := e n
    have v := t n
    simp only [alt,smul_add,sum_add_distrib] at u v ⊢
    rw [u,v,add_zero]
  exact ⟨fun P Q u => plus (x.first P Q u) (y.first P Q u),
    fun P Q u => plus (x.last P Q u) (y.last P Q u)⟩

def indexPrice (j d : ℕ) [NeZero d] : Value (Fin (j+1)) :=
  fun P Q => atLevel j (SG.rotation (j+1) d (crossing d P Q).iso.index)

def signPrice (j d : ℕ) [NeZero d] : Value (Fin (j+1)) :=
  fun P Q => Orbits.sign (atLevel j (SG.sign (j+1) d)) (crossing d P Q).iso.perm

theorem index_degree [NeZero d] (u : d ≤ j+1) : Edges (j+2) (indexPrice j d) := by
  let r := (atLevel j).comp (SG.rotation (j+1) d)
  have e : @indexPrice j d _ = @total _ _ _ _ _ (Orders.rotation fun i => r (-i)) := by
    funext m n P Q
    exact ((aligned d P Q).rotation_total r).symm
  rw [e]
  exact Patterns.edges _ (by rw [Fintype.card_fin];omega)

theorem sign_degree (j d : ℕ) [NeZero d] : Edges (j+2) (signPrice j d) := by
  by_cases u : j+1 < d+d
  · constructor <;> intro m n P Q v t <;> simp [alt,signPrice,sign_vanish u,LowPeriods.sign_zero]
  have e : @signPrice j d _ =
      @total _ _ _ _ _ (Orders.inversion d (atLevel j (SG.sign (j+1) d))) := by
    funext m n P Q
    exact ((aligned d P Q).inversion_total _).symm
  rw [e]
  exact Patterns.edges _ (by rw [Fintype.card_sum,Fintype.card_fin];omega)

def coordinate (j : ℕ) : Value (Fin (j+1)) :=
  fun P Q => atLevel j ((SG.rule (j+1)).cost (ints P) (ints Q))

theorem separate_degree (j : ℕ) : Edges (j+2) (coordinate j) := by
  have e {m n} (P : Mat m n) (Q : Mat n m) :
      coordinate j P Q = ∑ i : Fin (j+1), (indexPrice j (i.val+1) P Q +
        signPrice j (i.val+1) P Q) := by
    rw [coordinate,SG.natural,SG.price_eq,map_sum]
    exact sum_congr rfl fun i _ => level j (i.val+1) P Q
  constructor
  · intro m n P Q v t
    simp only [e]
    rw [linear]
    exact sum_eq_zero fun i _ => (edge_sum (index_degree i.isLt)
      (sign_degree j (i.val+1))).first P Q v t
  · intro m n P Q v t
    simp only [e]
    rw [linear]
    exact sum_eq_zero fun i _ => (edge_sum (index_degree i.isLt)
      (sign_degree j (i.val+1))).last P Q v t

end WilliamsSSE.Paper.Sharp
end
