import Paper.LanguageBiInfinite

/-! # Entropy of a two-sided edge shift from its language -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Words.Language
open Matrix Finset Filter
variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℕ} {i j : I}
  {n : ℕ}

theorem language_eq (p : Essential A) (n : ℕ) :
    blocks A n = (strings A n : Set (List (Letter A))) := by
  ext s
  simp only [blocks,Set.mem_ofPred_eq,Finset.mem_coe,strings,mem_biUnion,mem_univ,true_and]
  constructor
  · rintro ⟨w,q,rfl⟩
    exact ⟨_,by simpa only [prefix_eq] using q.ray.mem n⟩
  rintro ⟨i,e⟩
  obtain ⟨v,r,_,b⟩ := to_ray p e
  obtain ⟨w,q,h⟩ := to_shift p r
  exact ⟨w,q,by simpa only [prefix_eq,h] using b⟩

theorem block_count (p : Essential A) (n : ℕ) :
    (blocks A (n+1)).ncard = mass (A ^ (n+1)) := by
  rw [language_eq p,Set.ncard_coe_finset,strings_card]

def EntropyZero (A : Matrix I I ℕ) : Prop :=
  Tendsto (fun n : ℕ => Real.log ((blocks A n).ncard : ℝ) / n) atTop (nhds 0)

theorem entropy_zero (p : Essential A) (h : ZeroEntropy A) : EntropyZero A := by
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n e
  cases n with
  | zero => omega
  | succ n => rw [block_count p]

end WilliamsSSE.Paper.Words.Language
end
