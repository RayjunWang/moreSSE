import Paper.FactorEntries

/-! # The compact companion, with delay levels indexed by elapsed time -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Factorial
open Williams WilliamsSSE.Bridge Polynomial
open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Symbols
variable {N n j m k : ℕ} {u v z : Z} {R : Type} [CommRing R]
variable (a : SG.Vector N)
open Williams.PositiveDelay
variable {i d h : ℕ}

open Matrix Williams.StationaryTriangles
variable {M : Type} [AddCommGroup M] [Module Z M]
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {K : Type} [Semiring K]

abbrev Deck (m : ℕ) (I : Type) := Fin (m+1) × I

def block (G : ℕ → Matrix I I K) (i j : Fin (m+1)) : Matrix I I K :=
  if j = 0 then G i.val else if j.val = i.val+1 then 1 else 0

def compact (m : ℕ) (G : ℕ → Matrix I I K) : Matrix (Deck m I) (Deck m I) K :=
  Matrix.of fun r s => block G r.1 s.1 r.2 s.2

def repeatBlock (m : ℕ) (D : Matrix I J K) : Matrix (Deck m I) (Deck m J) K :=
  Matrix.of fun r s => if r.1 = s.1 then D r.2 s.2 else 0

omit [Fintype I] [Fintype J] [DecidableEq J] in
theorem compact_home (G : ℕ → Matrix I I K) (i : Fin (m+1)) (l j : I) :
    compact m G (i,l) (0,j) = G i.val l j := by simp [compact,block]

omit [Fintype I] [Fintype J] [DecidableEq J] in
theorem compact_next (G : ℕ → Matrix I I K) (i : Fin (m+1)) (l j : I) (t : Fin m) :
    compact m G (i,l) (t.succ,j) =
      if i = t.castSucc ∧ l = j then 1 else 0 := by
  have h : t.val = i.val ↔ i=t.castSucc := ⟨fun e => Fin.ext e.symm,fun e => e ▸ rfl⟩
  by_cases b : i=t.castSucc <;> simp [compact,block,h,b,one_apply]

theorem commute {G : ℕ → Matrix I I K} {H : ℕ → Matrix J J K} (m : ℕ) {D : Matrix I J K}
    (e : ∀ n, D * H n = G n * D) :
    repeatBlock m D * compact m H = compact m G * repeatBlock m D := by
  ext ⟨i,r⟩ ⟨j,s⟩
  have t : D * block H i j = block G i j * D := by
    unfold block
    split
    · exact e _
    split <;> simp
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,repeatBlock,compact,of_apply,
    ite_mul,mul_ite,zero_mul,mul_zero]
  simpa only [Matrix.mul_apply,← Finset.ite_sum_zero,Finset.sum_ite_eq,Finset.sum_ite_eq',
    Finset.mem_univ,if_true] using congrFun (congrFun t r) s

omit [Fintype I] [Fintype J] [DecidableEq J] in
theorem ints_compact (m : ℕ) (G : ℕ → Matrix I I ℕ) :
    ints (compact m G) = compact m (fun n => ints (G n)) := by
  ext ⟨i,r⟩ ⟨j,s⟩
  cases j using Fin.cases with
  | zero => simp only [ints_apply,compact_home]
  | succ j => simp [ints_apply,compact_next]

end WilliamsSSE.Paper.Factorial
end
