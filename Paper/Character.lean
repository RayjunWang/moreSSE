import Paper.Stationary

/-!
# The finite abelian obstruction on the stationary group

For each cutoff and each ordered stationary arrow the class is independent
of the representing delay and matrix. On self-arrows it is a homomorphism.
Its kernel is precisely the realized subgroup beyond the missing periods.
-/

set_option autoImplicit false
namespace WilliamsSSE.Paper.Stationary
open Williams Williams.Components Williams.PositiveDelay Signed SG
noncomputable section
open scoped Classical

variable {m n k N : ℕ} {A : Mat m m} {B : Mat n n}
  {U : Mat m n} {V : Mat n m} {a b : SG.Vector N}

theorem forget_delay (t : ℕ) (h : WordCost N A B (A^t * U) a) :
    WordCost N A B U a := by
  obtain ⟨l,w⟩ := h
  exact ⟨l+t,by rwa [pow_add,Matrix.mul_assoc]⟩

theorem comp_cost {X : Mat m m} (e : A * X = X * A)
    (h : WordCost N A A X a) (w : WordCost N A B U b) :
    WordCost N A B (X*U) (a+b) := by
  obtain ⟨k,h⟩ := h
  obtain ⟨l,w⟩ := w
  have hh := h.join w
  refine ⟨k+l,?_⟩
  rw [← ints_mul,← shift_product e] at hh
  exact hh

abbrev Values (A : Mat m m) (N : ℕ) := SG.Vector N ⧸ SG.group A N

def chosen (N : ℕ) (x : Rep A B) : SG.Vector N := (exists_cost N x.lag).choose

theorem chosen_spec (N : ℕ) (x : Rep A B) : WordCost N A B x.U (chosen N x) :=
  (exists_cost N x.lag).choose_spec

def valueRep (N : ℕ) (x : Rep A B) : Values A N := QuotientAddGroup.mk (chosen N x)

theorem same_value (N : ℕ) {x y : Rep A B} (h : x.Same y) :
    valueRep N x = valueRep N y := by
  obtain ⟨i,j,_,e⟩ := h
  have hx := SG.reverse_lag ((SG.reverse_lag x.lag).delay i)
  obtain ⟨c,hc⟩ := exists_cost N hx
  have hu := forget_delay i hc
  rw [e] at hc
  exact (SG.invariant (chosen_spec N x) hu).trans (SG.invariant (forget_delay j hc) (chosen_spec N y))

def value (N : ℕ) : Actions A B → Values A N :=
  Quotient.lift (valueRep N) (fun _ _ h => same_value N h)

theorem value_of_cost {x : Rep A B} (w : WordCost N A B x.U a) :
    value N (action x) = QuotientAddGroup.mk a :=
  SG.invariant (chosen_spec N x) w

theorem value_add (N : ℕ) (x : Actions A A) (y : Actions A B) :
    value N (compose x y) = value N x + value N y := by
  obtain ⟨u,rfl⟩ := cases_action x
  obtain ⟨v,rfl⟩ := cases_action y
  have h := comp_cost u.lag.left (chosen_spec N u) (chosen_spec N v)
  exact (value_of_cost (x:=u.comp v) h).trans (QuotientAddGroup.mk_add _ _ _)

/-- A cutoff test stated on the actual stationary classes. -/
theorem realized_iff (ha : PrimitiveGraph A) (hb : PrimitiveGraph B)
    (h : Tail A N) (x : Actions A B) : realized x ↔ value N x = 0 := by
  obtain ⟨u,rfl⟩ := cases_action x
  rw [value_of_cost (x:=u) (chosen_spec N u),QuotientAddGroup.eq_zero_iff]
  exact vector_criterion ha hb u.lag h _ (chosen_spec N u)

/-- The signed-vector homomorphism on self-actions, written multiplicatively
only to use the group quotient API. -/
def character (A : Mat m m) (N : ℕ) : Actions A A →* Multiplicative (Values A N) :=
  MonoidHom.mk' (fun x => Multiplicative.ofAdd (value N x)) fun x y =>
    congrArg Multiplicative.ofAdd (value_add N x y)

theorem finite_quotient (A : Mat m m) (N : ℕ) :
    Finite (Actions A A ⧸ (character A N).ker) ∧
    ∀ x y : Actions A A ⧸ (character A N).ker, x * y = y * x := by
  let e := QuotientGroup.quotientKerEquivRange (character A N)
  refine ⟨Finite.of_injective e e.injective,fun x y => e.injective ?_⟩
  rw [map_mul,map_mul,mul_comm]

theorem ker_iff (ha : PrimitiveGraph A) (h : Tail A N) (x : Actions A A) :
    x ∈ (character A N).ker ↔ realized x := by
  rw [realized_iff ha ha h,MonoidHom.mem_ker]
  exact Iff.rfl

theorem trivial_iff (e : A = 1) (x : Actions A A) : realized x := by
  obtain ⟨u,rfl⟩ := cases_action x
  exact SG.trivial_pair u.lag e e

/-- Corollary 14.1, second assertion, including the one-point case. -/
theorem normal_finite_abelian (ha : PrimitiveGraph A) :
    ∃ H : Subgroup (Actions A A), ∃ _ : H.Normal,
      (∀ x, x ∈ H ↔ realized x) ∧ Finite (Actions A A ⧸ H) ∧
        ∀ x y : Actions A A ⧸ H, x*y = y*x := by
  let : Nonempty (Fin m) := ha.1
  rcases Growth.dichotomy ha with ⟨_,e⟩|⟨p,hp,hd⟩
  · refine ⟨(character A 0).ker,inferInstance,fun x => ?_,finite_quotient A 0⟩
    have hr := trivial_iff e x
    refine ⟨fun _ => hr, fun _ => ?_⟩
    obtain ⟨u,rfl⟩ := cases_action x
    change valueRep 0 u = 0
    exact (QuotientAddGroup.eq_zero_iff _).mpr (SG.necessary hr (chosen_spec 0 u))
  · have ht : Tail A (32*p*p) := fun d _ h => Growth.exists_period hd hp d h.le
    exact ⟨(character A _).ker,inferInstance,ker_iff ha ht,finite_quotient A _⟩

end
end WilliamsSSE.Paper.Stationary
