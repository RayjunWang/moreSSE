import Paper.Schedule
import Paper.IndexArithmetic
import Mathlib.Order.Interval.Finset.Fin

/-!
# Selecting the ranked move without a variable-length list operation
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit
open Rates Enrollment
open scoped Classical

section
variable {J : Type} [LinearOrder J] (s : Finset J)

def before (e : J) := (s.filter (· < e)).card

theorem rank_emb (i : Fin s.card) :
    before s (s.orderEmbOfFin rfl i) = i.val := by
  let f := s.orderEmbOfFin rfl
  have he : s.filter (· < f i) = (Finset.Iio i).map f.toEmbedding := by
    ext x
    rw [Finset.mem_filter,Finset.mem_map]
    constructor
    · rintro ⟨hx,h⟩
      have hx' : x ∈ Set.range f := by
        rw [show f = s.orderEmbOfFin rfl from rfl,Finset.range_orderEmbOfFin]
        exact hx
      obtain ⟨j,rfl⟩ := hx'
      exact ⟨j,Finset.mem_Iio.mpr (f.lt_iff_lt.mp h),rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨s.orderEmbOfFin_mem _ _,f.lt_iff_lt.mpr (Finset.mem_Iio.mp hj)⟩
  exact (congrArg Finset.card he).trans ((Finset.card_map _).trans (Fin.card_Iio _))

theorem rank_iff (i : Fin s.card) (e : J) :
    s.orderEmbOfFin rfl i = e ↔ e ∈ s ∧ before s e = i.val := by
  constructor
  · rintro rfl
    exact ⟨s.orderEmbOfFin_mem _ _,rank_emb _ _⟩
  · rintro ⟨he,h⟩
    have he' : e ∈ Set.range (s.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact he
    obtain ⟨j,rfl⟩ := he'
    rw [rank_emb] at h
    exact congrArg _ (Fin.ext h.symm)

end

variable {p : Params} {s : State p.d}

theorem permitted_bounds (h : s.odd) (a : Option (Move p.d)) :
    0 < (s.permitted a).card ∧ (s.permitted a).card ≤ 2^p.g := by
  have b := State.menu_size (p:=p) s h a
  rw [State.menu,Finset.length_sort] at b
  have := p.d_ge
  exact ⟨by omega,b.2.trans p.move_capacity⟩

theorem chosen_iff (h : s.odd) (a : Option (Move p.d)) (u : Field p.g) (e : Move p.d) :
    State.pick p s h a u = e ↔
      e ∈ s.permitted a ∧ before (s.permitted a) e = u.val % (s.permitted a).card := by
  let v := s.permitted a
  have hlen : (s.menu a).length = v.card := Finset.length_sort ..
  let j : Fin v.card := ⟨u.val % v.card,Nat.mod_lt _ (permitted_bounds (p:=p) h a).1⟩
  have hidx : State.pick p s h a u = v.orderEmbOfFin rfl j := by
    rw [Finset.orderEmbOfFin_apply]
    unfold State.pick
    have hi : u.val % (s.menu a).length = j.val := congrArg (u.val % ·) hlen
    have hu : u.val % (s.menu a).length < (s.menu a).length := by rw [hlen]; exact j.isLt
    have hj : j.val < (s.menu a).length := by rw [hlen]; exact j.isLt
    exact congrArg (s.menu a).get (show (⟨_,hu⟩ : Fin (s.menu a).length) =
      ⟨_,hj⟩ from Fin.ext hi)
  rw [hidx]
  exact rank_iff v j e

variable {A K : ℕ → Type} {S : Ports A} {v : ℕ → ℕ}

theorem Gets.count [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    (hv : Poly v) (hk : Poly (fun n => Fintype.card (K n)))
    {u : ∀ n, A n → Finset (K n)}
    (h : ∀ i : ∀ n, K n, Test S (fun n x => i n ∈ u n x)) :
    Gets S (num v) (fun n x => (u n x).card) := by
  have hh : Gets S (num v) (fun n x => ∑ i : K n, if i ∈ u n x then 1 else 0) :=
    nsum hv hk fun i => ite (narrow_num hv) (h i) (fixed _) (fixed _)
  exact hh.congr fun n x => by simp

theorem Gets.rank [∀ n, LinearOrder (K n)] [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    (hv : Poly v) (hk : Poly (fun n => Fintype.card (K n)))
    {u : ∀ n, A n → Finset (K n)}
    (h : ∀ i : ∀ n, K n, Test S (fun n x => i n ∈ u n x)) (j : ∀ n, K n) :
    Gets S (num v) (fun n x => before (u n x) (j n)) := by
  unfold before
  apply count hv hk
  intro i
  exact ((h i).and (Test.const fun n => i n < j n)).congr fun n x => by simp

def indicator (K : ℕ → Type) : Ports K := codeOf (fun _ i x => decide (x = i))

theorem narrow_indicator [∀ n, Fintype (K n)]
    (hk : Poly fun n => Fintype.card (K n)) : Narrow (indicator K) :=
  narrow_codeOf _ hk

theorem Gets.indicator [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    (hk : Poly fun n => Fintype.card (K n)) {u : ∀ n, A n → K n}
    (h : ∀ j : ∀ n, K n, Test S (fun n x => u n x = j n)) :
    Gets S (Circuit.indicator K) u :=
  by_bits (fun _ i x => decide (x = i)) hk h

theorem Gets.matchesAt {u : ∀ n, A n → K n} (h : Gets S (Circuit.indicator K) u)
    (j : ∀ n, K n) : Test S (fun n x => u n x = j n) :=
  h.probe (b:=fun n x => decide (x = j n)) (fun _ => ⟨_,rfl⟩)

end SSEID.Circuit
end
