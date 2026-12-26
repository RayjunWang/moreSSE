import Paper.DilationAction

/-! # Reduction to exchange terms and the case of odd primes -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Dilation
open Williams Williams.StationaryTriangles Matrix Patterns Signed Orders Periods
open scoped Fin.CommRing Fin.NatCast
variable {m n d N k j c : ℕ} [NeZero m] [NeZero d]
open Bridge Williams.PositiveDelay Polynomial
open Decoration Orbits
variable {q p r i : ℕ} [NeZero q]
variable {G : Type} [AddCommGroup G] {hn : 0 < N}

def PrimaryZero (hn : 0 < N) (p c : ℕ) :=
  ∀ v, action hn c v ∈ away p _

theorem image (f : SG.Vector N →+ G) (pp : Nat.Prime p) (pc : p ∣ c) (r : 1 < m)
    (b : ∀ d : ℕ, ∀ [NeZero d], m ∣ d → f (SG.sign N d) ∈ away p G) :
    f (action hn c (generator N m)) ∈ away p G := by
  rw [on_generator hn c r]
  exact accumulate ((away p G).comap f) (fun d _ => away_map f (away_rotation pp pc N m d)) b

theorem test (pp : Nat.Prime p)
    (a : ∀ m : ℕ, ∀ [NeZero m], p ∣ m → action hn c (generator N m) ∈ away p _) :
    PrimaryZero hn p c := by
  intro v
  rw [decompose v,map_sum]
  apply (away p _).sum_mem
  intro i _
  rw [map_nsmul]
  apply (away p _).nsmul_mem
  by_cases h : p ∣ i.val+1
  · exact a _ h
  exact away_map _ ⟨i.val+1,pp.coprime_iff_not_dvd.mpr h,killed _ _⟩

theorem reduce_exchange (pp : Nat.Prime p) (pc : p ∣ c)
    (b : ∀ d : ℕ, ∀ [NeZero d], p ∣ d → SG.sign N d ∈ away p _) :
    PrimaryZero hn p c := by
  apply test pp
  intro m _ h
  have e := pp.one_lt.trans_le (Nat.le_of_dvd (NeZero.pos m) h)
  exact image (hn:=hn) (AddMonoidHom.id _) pp pc e (fun d _ v => b _ (h.trans v))

theorem odd (pp : Nat.Prime p) (np : p ≠ 2) (pc : p ∣ c) : PrimaryZero hn p c := by
  apply reduce_exchange pp pc
  intro d _ _
  have h := Nat.coprime_primes pp Nat.prime_two
  exact ⟨2,h.mpr np,by rw [two_smul,SG.twice]⟩

theorem no_exchange (e : N < 4) (pc : 2 ∣ c) : PrimaryZero hn 2 c := by
  apply reduce_exchange Nat.prime_two pc
  intro d _ h
  have a : 2 ≤ d := Nat.le_of_dvd (NeZero.pos d) h
  rw [SG.link,SG.outside N (d+d) (by omega),SG.beyond N (d+d) (by omega),
    AddMonoidHom.zero_apply,add_zero]
  exact (away _ _).zero_mem

end WilliamsSSE.Paper.Dilation
end
