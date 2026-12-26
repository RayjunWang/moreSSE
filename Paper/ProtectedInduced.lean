import Paper.ProtectedWords

/-! # The induced graph is exactly the permutation of the selected phases -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Protected
open Williams Williams.Components Signed Periods Streams
open Matrix Function Finset
open Classical
variable {m n p d b k a i j r s w L u t : ℕ}
variable {A : Mat m m} {x y z : Seq m}
open Williams.Restriction.Windows (Same Repeats)
variable {F G : Finset (Seq m)} {N K e : ℕ}

def Family.vertex (f : Family A e w n F) (x : F) : Words A (w+1) :=
  block _ x.val (f.members _ x.property).1

def Family.succ (f : Family A e w n F) (x : F) : F :=
  ⟨shift x.val,f.closed _ x.property⟩

theorem Family.permutation (f : Family A e w n F) : Bijective f.succ := by
  apply (Finite.surjective_iff_bijective).mp
  intro x
  have h (d : ℕ) : shift^[d] x.val ∈ F := by
    induction d with
    | zero => exact x.property
    | succ i ih => rw [iterate_succ_apply']; exact f.closed _ ih
  obtain ⟨d,t⟩ := Nat.exists_eq_succ_of_ne_zero (f.members _ x.property).2.1.ne'
  refine ⟨⟨_,h d⟩,Subtype.ext ?_⟩
  have v : shift^[period x.val] x.val = x.val := isPeriodicPt_minimalPeriod _ _
  rw [t,iterate_succ_apply'] at v
  exact v

theorem Family.names (f : Family A e w n F) : Injective f.vertex := by
  intro x y g
  have q := block_read _ _ g
  exact Subtype.ext (f.distinct _ x.property _ y.property (fun i t => q i (by omega)))

theorem Family.induced (f : Family A e w n F) (x y : F) :
    adjacent (f.vertex x) (f.vertex y) ↔ f.succ x = y := by
  constructor
  · intro t
    exact Subtype.ext (f.distinct _ (f.closed _ x.property) _ y.property (follows _ _ t))
  rintro rfl
  exact moves _ _

theorem lower [Nonempty (Fin m)] (a : Growth.Double A p) (hp : 0 < p)
    (v : k*p ≤ n) : 2^k ≤ Fintype.card (Words A n) := by
  obtain ⟨C⟩ := code a hp (le_refl (k*p+p))
  let f : Bits k → Words A n := fun x => block n _ (C.legal x)
  have g : Injective f := by
    intro x y e
    have l := block_read _ _ e
    exact C.read x y (fun i h => l _ (h.trans_le v))
  simpa [Bits,Fintype.card_fun] using Fintype.card_le_of_injective f g

theorem Family.outside [Nonempty (Fin m)] (a : Growth.Double A p) (hp : 0 < p)
    (f : Family A e w n F) (c : k*p ≤ w+1) (l : F.card < 2^k) :
    ∃ v, ∀ x : F, f.vertex x ≠ v := by
  by_contra! t
  have u := Fintype.card_le_of_surjective f.vertex t
  have b := lower a hp c
  exact l.not_ge (by simpa using b.trans u)

end WilliamsSSE.Paper.Protected
end
