import Paper.CentralPolynomial
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.Polynomial.Eval.Irreducible

/-! # Irreducibility test in prime degree -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central
open Polynomial
variable {n d : ℕ} {g : Fin n → ℤ} {R : Type} [CommRing R] {z : R}

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def Fixed (g : Fin n → ℤ) : Prop :=
  ∀ (K : Type) [Field K] [CharP K 5] (x : K), Relation g x → x^(5^n)=x

theorem root_relation {F : Type} [Field F] {q : F[X]}
    (v : q ∣ (polynomial g).map (algebraMap ℤ F)) : Relation g (AdjoinRoot.root q) :=
  (eval_poly (R := F) _).mp (by rw [AdjoinRoot.aeval_eq,AdjoinRoot.mk_eq_zero];exact v)

theorem factor_degree (f : Fixed g) {q : (ZMod 5)[X]} (h : Irreducible q)
    (v : q ∣ (polynomial g).map (algebraMap ℤ (ZMod 5))) : q.natDegree ∣ n := by
  let : Fact (Irreducible q) := ⟨h⟩
  let : CharP (AdjoinRoot q) 5 := charP_of_injective_algebraMap' (ZMod 5) 5
  let : Module.Finite (ZMod 5) (AdjoinRoot q) := Module.Finite.of_basis (AdjoinRoot.powerBasis h.ne_zero).basis
  let : Finite (AdjoinRoot q) := Module.finite_of_finite (ZMod 5)
  rw [← AdjoinRoot.powerBasis_dim h.ne_zero,← PowerBasis.finrank,
    ← FiniteField.orderOf_frobeniusAlgHom]
  apply orderOf_dvd_of_pow_eq_one
  apply AdjoinRoot.algHom_ext
  rw [AlgHom.coe_pow,FiniteField.coe_frobeniusAlgHom,pow_iterate,ZMod.card,AlgHom.one_apply]
  exact f _ _ (root_relation v)

theorem irreducible_poly (hp : Nat.Prime n) (w : ∀ x : ZMod 5, ¬Relation g x) (f : Fixed g) :
    Irreducible ((polynomial g).map (algebraMap ℤ ℚ)) := by
  have t := monic_poly g hp.pos
  apply (t.irreducible_iff_irreducible_map_fraction_map).mp
  apply t.irreducible_of_irreducible_map (algebraMap ℤ (ZMod 5))
  have a : ((polynomial g).map (algebraMap ℤ (ZMod 5))).natDegree=n :=
    (t.natDegree_map _).trans (degree_poly g hp.pos)
  obtain ⟨q,h,v⟩ := exists_irreducible_of_natDegree_pos (a.symm ▸ hp.pos :
    0 < ((polynomial g).map (algebraMap ℤ (ZMod 5))).natDegree)
  rcases (Nat.dvd_prime hp).mp (factor_degree f h v) with e|e
  · obtain ⟨x,r⟩ := exists_root_of_degree_eq_one (p := q) (by
      rw [degree_eq_natDegree h.ne_zero,e,Nat.cast_one])
    exfalso
    apply w x
    apply (eval_base _).mp
    obtain ⟨y,u⟩ := v
    rw [IsRoot,u,eval_mul,r,zero_mul]
  exact (associated_of_dvd_of_natDegree_le v (t.map _).ne_zero (by rw [a,e])).irreducible h


end WilliamsSSE.Paper.Central
end

