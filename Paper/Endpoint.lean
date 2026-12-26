import Paper.Active
import Paper.Cost
import Mathlib.Data.Nat.Find

/-!
# Padding and the enrollment map in Section 22.2

At every length the map is total and length preserving. At an eligible
length the first coordinates decode to a uniform seed. Every preimage of
the padded public output gives the required witness, independently of the
ignored suffix. The probability comparison is exact for every inverter.
-/
set_option autoImplicit false

namespace SSEID

def level (n : ℕ) : Params := ⟨n+1, Nat.succ_pos _⟩

namespace Endpoint
open Codec Binding Enrollment Game

variable {N : ℕ} {p : Params}

theorem param_le (p : Params) : p.lam ≤ p.threshold := by
  have h : p.lam ^ 1 ≤ p.lam ^ 3 := Nat.pow_le_pow_right p.pos (by decide)
  rw [pow_one] at h
  exact h.trans p.threshold_bounds.1

def levelIndex (N : ℕ) : ℕ :=
  Nat.findGreatest (fun i => (level i).threshold ≤ N) N

def parameter (N : ℕ) : Params := level (levelIndex N)

theorem fits (hN : (level 0).threshold ≤ N) :
    (parameter N).threshold ≤ N :=
  Nat.findGreatest_spec (P:=fun i => (level i).threshold ≤ N)
    (Nat.zero_le N) hN

theorem maximal (h : p.threshold ≤ N) : p.lam ≤ (parameter N).lam := by
  cases p with
  | mk m hm =>
    cases m with
    | zero => omega
    | succ n =>
      have hq : (level n).threshold ≤ N := h
      have hn : n+1 ≤ N := (param_le (level n)).trans hq
      exact Nat.succ_le_succ
        (Nat.le_findGreatest (P:=fun i => (level i).threshold ≤ N) (by omega : n ≤ N) hq)

theorem below_next (N : ℕ) : N < (level (parameter N).lam).threshold := by
  by_contra! h
  have ht := maximal h
  change (parameter N).lam + 1 ≤ (parameter N).lam at ht
  omega

theorem length_range (hN : (level 0).threshold ≤ N) :
    (parameter N).lam ^ 3 ≤ N ∧ N < 357 * ((parameter N).lam + 1) ^ 3 :=
  ⟨(parameter N).threshold_bounds.1.trans (fits hN),
    (below_next N).trans_le (level (parameter N).lam).threshold_bounds.2⟩

def bounded {p : Params} (M : NSquare p.d) (h : wellFormed p.b M) : BMat p :=
  fun i j => ⟨M i j, (h i j).2⟩

def pair (p : Params) (r : Seed p) : BMat p × BMat p :=
  (bounded (first p r) (keygen_correct p r).1,
   bounded (last p r) (keygen_correct p r).2.1)

def unpack (p : Params) (q : BMat p × BMat p) : Protocol.Public p :=
  ((fun i j => (q.1 i j).val),(fun i j => (q.2 i j).val))

theorem unpack_pair (p : Params) (r : Seed p) :
    unpack p (pair p r) = Protocol.Adversary.publicKey p r := rfl

def splitCoins (p : Params) (N : ℕ) (h : p.threshold ≤ N) :
    Vec N ≃ Seed p × Vec (N-p.m) :=
  (castWidth (join (seed p) (Equiv.refl (Vec (N-p.m)))) (by
    unfold Params.threshold at h
    omega)).symm

def pad (p : Params) (N : ℕ) (h : p.threshold ≤ N) (q : BMat p × BMat p) : Vec N :=
  castWidth (join (endpoints p) (Equiv.refl (Vec (N-p.endpointBits)))) (by
    unfold Params.threshold at h
    omega) (q,0)

theorem pad_injective (h : p.threshold ≤ N) : Function.Injective (pad p N h) := by
  intro x y he
  have hN : p.endpointBits + (N-p.endpointBits) = N := by
    unfold Params.threshold at h
    omega
  exact congrArg Prod.fst ((castWidth
    (join (endpoints p) (Equiv.refl (Vec (N-p.endpointBits)))) hN).injective he)

def atLength (p : Params) (N : ℕ) (h : p.threshold ≤ N) (x : Vec N) : Vec N :=
  pad p N h (pair p ((splitCoins p N h x).1))

def family (N : ℕ) (x : Vec N) : Vec N :=
  if h : (level 0).threshold ≤ N then atLength (parameter N) N (fits h) x else x

theorem uniform_prefix (p : Params) (N : ℕ) (h : p.threshold ≤ N) (T : Seed p → ℚ) :
    avg (fun x => T (splitCoins p N h x).1) = avg T := by
  calc
    _ = avg (fun z : Seed p × Vec (N-p.m) => T z.1) :=
      avg_equiv (splitCoins p N h) _ _ (fun _ => rfl)
    _ = _ := by
      rw [avg_pair]
      exact avg_congr (fun a => avg_const (A:=Vec (N-p.m)) (T a))

theorem output_law (N : ℕ) (h : (level 0).threshold ≤ N) (T : Vec N → ℚ) :
    avg (fun x => T (family N x)) =
    avg (fun r => T (pad (parameter N) N (fits h) (pair (parameter N) r))) := by
  simp only [family, dif_pos h]
  exact uniform_prefix _ _ (fits h)
    (fun r => T (pad (parameter N) N (fits h) (pair (parameter N) r)))

/-- The public reduction uses only the claimed endpoint pair and a preimage. -/
def convert (p : Params) (N : ℕ) (h : p.threshold ≤ N) (x : Vec N) : Factors p.d p.h :=
  witness p (splitCoins p N h x).1

theorem converts (h : p.threshold ≤ N) (q : BMat p × BMat p) (x : Vec N)
    (he : atLength p N h x = pad p N h q) :
    Protocol.statement p (unpack p q) (convert p N h x) := by
  have hh : pair p (splitCoins p N h x).1 = q := pad_injective h he
  subst q
  exact Protocol.key_statement _ _

variable {R : Type} [Fintype R]

noncomputable def inverseSuccess (N : ℕ) (I : Vec N → R → Vec N) :=
  avg (fun x => avg (fun u => hit (family N (I (family N x) u) = family N x)))

noncomputable def wordSuccess (p : Params) (N : ℕ) (h : p.threshold ≤ N)
    (I : Vec N → R → Vec N) :=
  avg (fun r : Seed p => avg (fun u => hit
    (Protocol.statement p (unpack p (pair p r))
      (convert p N h (I (pad p N h (pair p r)) u)))))

theorem inversion_bound (N : ℕ) (h : (level 0).threshold ≤ N) (I : Vec N → R → Vec N) :
    inverseSuccess N I ≤ wordSuccess (parameter N) N (fits h) I := by
  let f (out : Vec N) := avg (fun u => hit (family N (I out u) = out))
  change avg (fun x => f (family N x)) ≤ _
  rw [output_law N h f]
  apply avg_le
  intro r
  apply avg_le
  intro u
  let q := pair (parameter N) r
  let out := pad (parameter N) N (fits h) q
  by_cases he : family N (I out u) = out
  · have hv : atLength (parameter N) N (fits h) (I out u) = out := by
      simpa only [family, dif_pos h] using he
    exact (hit_bounds _).2.trans_eq (hit_pos (converts (fits h) q _ hv)).symm
  · exact (hit_neg he).trans_le (hit_bounds _).1

end Endpoint
end SSEID
