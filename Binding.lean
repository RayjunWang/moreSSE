import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Session-wide binding with a binary Toeplitz matrix

This is an integer counting theorem for arbitrary G. It does not assume
pseudorandomness. The finite space of verifier messages has size 2^(k+L-1).
-/

namespace SSEID.Binding
noncomputable section
open scoped Classical

abbrev Vec (n : ℕ) := Fin n → ZMod 2
variable {L k t : ℕ}

/-- Position in the diagonal seed. -/
def tap (a : Fin k) (j : Fin L) : Fin (k+L-1) :=
  ⟨a.val + (L-1-j.val), by omega⟩

def toe (D : Vec (k+L-1)) (m : Vec L) : Vec k :=
  fun a => ∑ j, D (tap a j) * m j

theorem toe_sub (D : Vec (k+L-1)) (u v : Vec L) :
    toe (k:=k) D (u-v) = toe (k:=k) D u - toe (k:=k) D v := by
  funext a
  simp only [toe, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private def support (m : Vec L) : Finset (Fin L) :=
  Finset.univ.filter (fun j => m j ≠ 0)

private theorem support_ne (m : Vec L) (hm : m ≠ 0) : (support m).Nonempty := by
  by_contra h
  apply hm
  funext j
  by_contra hj
  exact h ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩

private def first (m : Vec L) (hm : m ≠ 0) := (support m).min' (support_ne _ hm)

private theorem first_ne (m : Vec L) (hm : m ≠ 0) : m (first m hm) ≠ 0 :=
  (Finset.mem_filter.mp (Finset.min'_mem (support m) (support_ne _ hm))).2

private theorem first_le (m : Vec L) (hm : m ≠ 0) {j : Fin L} (hj : m j ≠ 0) :
    first m hm ≤ j :=
  Finset.min'_le (support m) j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)

/-- Retain all seed positions outside the k pivotal positions starting at p. -/
private def outside (D : Vec (k+L-1)) (p : ℕ) : Vec (L-1) :=
  fun a => if a.val < p then D ⟨a.val, by omega⟩ else D ⟨a.val+k, by omega⟩

private theorem outside_agree {p : ℕ} {D E : Vec (k+L-1)}
    (h : outside (k:=k) (L:=L) D p = outside (k:=k) (L:=L) E p)
    (hp : p ≤ L-1) (u : Fin (k+L-1)) (hu : u.val < p ∨ p+k ≤ u.val) :
    D u = E u := by
  rcases hu with hu|hu
  · have ha := congrFun h ⟨u.val, by omega⟩
    simpa [outside, hu] using ha
  · have ha := congrFun h ⟨u.val-k, by omega⟩
    have hn : ¬ u.val-k < p := by omega
    simp only [outside, hn, if_false] at ha
    have heq : (⟨u.val-k+k, by omega⟩ : Fin (k+L-1)) = u := Fin.ext (by dsimp; omega)
    rw [heq] at ha
    exact ha

/-- Fix a nonzero difference. The image and L-1 nonpivotal bits
jointly determine D. For each prescribed image there are at most 2^(L-1)
choices of D. -/
private theorem determined (m : Vec L) (hm : m ≠ 0) {D E : Vec (k+L-1)}
    (hout : outside (k:=k) (L:=L) D (L-1-(first m hm).val) =
            outside (k:=k) (L:=L) E (L-1-(first m hm).val))
    (hprod : toe (k:=k) D m = toe (k:=k) E m) : D = E := by
  let j0 := first m hm
  let p := L-1-j0.val
  have heq (n : ℕ) : ∀ u : Fin (k+L-1), u.val = n → D u = E u := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro u hu
      by_cases ho : u.val < p ∨ p+k ≤ u.val
      · exact outside_agree (k:=k) (L:=L) (p:=p) hout (by dsimp [p]; omega) u ho
      let a : Fin k := ⟨u.val-p, by omega⟩
      have hau : tap a j0 = u := by
        apply Fin.ext
        change u.val-p+p = u.val
        omega
      have hs : ∑ j, (D (tap a j) * m j - E (tap a j) * m j) = 0 := by
        rw [Finset.sum_sub_distrib]
        exact sub_eq_zero.mpr (congrFun hprod a)
      rw [Finset.sum_eq_single j0] at hs
      · rw [hau, ← sub_mul] at hs
        exact sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_right (first_ne m hm))
      · intro j _ hj
        by_cases hz : m j = 0
        · simp [hz]
        have hlt : j0 < j := lt_of_le_of_ne (first_le m hm hz) (Ne.symm hj)
        have ht : (tap a j).val < n := by
          have ht0 : a.val + (L-1-j0.val) = u.val := congrArg Fin.val hau
          change a.val + (L-1-j.val) < n
          omega
        rw [ih _ ht _ rfl, sub_self]
      · exact fun h => False.elim (h (Finset.mem_univ _))
  exact funext fun u => heq _ u rfl

def commit (G : Vec t → Vec k) (D : Vec (k+L-1)) (m : Vec L) (s : Vec t) : Vec k :=
  G s + toe D m

abbrev Claim (L t : ℕ) := Vec L × Vec t × Vec t

def Hit (G : Vec t → Vec k) (D : Vec (k+L-1)) (c : Claim L t) : Prop :=
  c.1 ≠ 0 ∧ toe (k:=k) D c.1 = G c.2.1 - G c.2.2

def Bad (L : ℕ) (G : Vec t → Vec k) (D : Vec (k+L-1)) : Prop :=
  ∃ c : Claim L t, Hit G D c

/-- Good D binds every commitment, irrespective of the number of openings. -/
theorem binding {G : Vec t → Vec k} {D : Vec (k+L-1)}
    (hg : ¬Bad L G D) (m m' : Vec L) (s s' : Vec t)
    (hc : commit G D m s = commit G D m' s') : m = m' := by
  by_contra hn
  apply hg
  refine ⟨(m-m',s',s), sub_ne_zero.mpr hn, ?_⟩
  change toe (k:=k) D (m-m') = G s' - G s
  rw [toe_sub]
  unfold commit at hc
  exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm _ (G s)]; exact hc)

private def pack (L : ℕ) (G : Vec t → Vec k) (D : {u // Bad L G u}) :
    Claim L t × Vec (L-1) :=
  let c := Classical.choose D.property
  let h : c.1 ≠ 0 := (Classical.choose_spec D.property).1
  (c, outside (k:=k) (L:=L) D.val (L-1-(first c.1 h).val))

private theorem pack_injective (L : ℕ) (G : Vec t → Vec k) :
    Function.Injective (pack L G) := by
  intro D E h
  let c := Classical.choose D.property
  let e := Classical.choose E.property
  have hc : Hit G D.val c := Classical.choose_spec D.property
  have he : Hit G E.val e := Classical.choose_spec E.property
  have hce : c = e := congrArg Prod.fst h
  have hz :
      outside (k:=k) (L:=L) D.val (L-1-(first c.1 hc.1).val) =
      outside (k:=k) (L:=L) E.val (L-1-(first e.1 he.1).val) := congrArg Prod.snd h
  apply Subtype.ext
  generalize c = u at hc hce hz
  generalize e = v at he hce hz
  subst v
  exact determined u.1 hc.1 hz (hc.2.trans he.2.symm)

theorem vec_card (n : ℕ) : Fintype.card (Vec n) = 2 ^ n := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- Under the prescribed output length, at most a 2^(-t) fraction of uniform
session strings are bad. No union bound over rounds or adaptive messages. -/
theorem binding_count (L : ℕ) (G : Vec t → Vec k) (hL : 0 < L) (hk : k = L+3*t) :
    Fintype.card {D // Bad L G D} * 2^t ≤ Fintype.card (Vec (k+L-1)) := by
  have h := Fintype.card_le_of_injective (pack L G) (pack_injective L G)
  unfold Claim at h
  simp only [Fintype.card_prod, vec_card] at h
  apply le_trans (Nat.mul_le_mul_right (2^t) h)
  rw [vec_card]
  simp only [← pow_add]
  apply le_of_eq
  congr 1
  omega


/-- For any nonzero difference, the Toeplitz image together with the
nonpivotal bits is an invertible coordinate change on the verifier seed. -/
def imageEquiv (k : ℕ) (m : Vec L) (h : m ≠ 0) :
    Vec (k+L-1) ≃ Vec k × Vec (L-1) :=
  let f (D : Vec (k+L-1)) :=
    (toe (k:=k) D m, outside (k:=k) (L:=L) D (L-1-(first m h).val))
  Equiv.ofBijective f (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    constructor
    · intro D E he
      exact determined m h (congrArg Prod.snd he) (congrArg Prod.fst he)
    · have hL : 0 < L := by
        let i := first m h
        exact Nat.zero_lt_of_lt i.isLt
      rw [Fintype.card_prod, vec_card, vec_card, vec_card, ← pow_add,
        show k + L - 1 = k + (L-1) by omega])

theorem imageEquiv_fst (m : Vec L) (h : m ≠ 0) (D : Vec (k+L-1)) :
    (imageEquiv k m h D).1 = toe D m := rfl

/-- Keep the exclusion of the zero difference in the exact union bound. -/
theorem bad_card (L : ℕ) (G : Vec t → Vec k) :
    Fintype.card {D // Bad L G D} ≤ (2^L - 1) * (2^t * 2^t) * 2^(L-1) := by
  let f (D : {D // Bad L G D}) :
      ({v : Vec L // v ≠ 0} × Vec t × Vec t) × Vec (L-1) :=
    ((⟨(pack L G D).1.1,(Classical.choose_spec D.property).1⟩,
      (pack L G D).1.2),(pack L G D).2)
  have hi : Function.Injective f := by
    intro D E he
    apply pack_injective L G
    exact congrArg (fun z => ((z.1.1.val,z.1.2),z.2)) he
  have hc := Fintype.card_le_of_injective f hi
  have hd : Fintype.card {v : Vec L // v ≠ 0} = 2^L - 1 := by
    rw [Fintype.card_subtype_compl (fun v : Vec L => v = 0), Fintype.card_subtype_eq, vec_card]
  simpa only [Fintype.card_prod,hd,vec_card] using hc

theorem bad_strict (L : ℕ) (G : Vec t → Vec k) (hL : 0 < L) (hk : k = L+3*t) :
    Fintype.card {D // Bad L G D} * 2^t < Fintype.card (Vec (k+L-1)) := by
  have hh : 2^L - 1 < (2:ℕ)^L := Nat.sub_lt (by positivity) (by decide)
  have hd := Nat.mul_le_mul_right (2^t) (bad_card L G)
  refine hd.trans_lt ?_
  calc
    _ < 2^L * (2^t * 2^t) * 2^(L-1) * 2^t := by gcongr
    _ = _ := by
      rw [vec_card]
      simp only [← pow_add]
      congr 1
      omega
end
end SSEID.Binding
