import Paper.Distinguisher
import Paper.LengthTransfer
import Paper.SuffixTest

/-!
# One bit of stretch from any one-way function in the circuit model
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Hill
open Game Binding Circuit Rates Finset
open scoped Classical
variable {X Y Z J : Type} {m n k d a b c : ℕ} {S : Code X}
open Filter

open Protocol
variable (F : ∀ n, Vec n → Vec n)

theorem fits (hx : m ∈ interval n) : seedLen (F n) ≤ (level m).tau := by
  have e := (stretch (F n)).trans ((sized (F n)).trans (mem_Ico.mp hx).1)
  exact (Nat.le_trans (Nat.le_succ _) e).trans (Nat.le_add_right m 2)

def family (m : ℕ) : BitGen (level m) :=
  if h : budgetLen 0 ≤ m then extend (F (index m)) (fits F (member h))
  else fun _ => 0

theorem at_length (hx : m ∈ interval n) :
    family F m = extend (F n) (fits F hx) := by
  have g := (increasing.monotone (Nat.zero_le _)).trans (mem_Ico.mp hx).1
  have e := selects hx
  subst n
  rw [family,dif_pos g]

theorem family_size (p : LengthPreservingSize F) : OneSize level (family F) := by
  obtain ⟨s,hs,bs⟩ := p
  refine ⟨_,(poly_offset 3).mul (index_poly (poly_gen hs)),fun m => ?_⟩
  dsimp only
  by_cases h : budgetLen 0 ≤ m
  · rw [at_length F (member h)]
    exact extend_cost _ _ (bs (index m))
  · rw [family,dif_neg h]
    exact (Builds.fixed _ _).bound (Nat.zero_le _)

theorem family_secure (h : OneWay F) : Secure (family F) := by
  rintro U ⟨w,_,t,⟨c,hc,ht⟩,he⟩
  apply by_advice (fun n => by unfold Binding.advantage; positivity)
  intro a ha
  obtain ⟨pa,ia⟩ := advice_poly ha
  choose y r hy using fun n =>
    test_select (F n) (fits F (ha n)) (t (a n)) (U (a n)) (he (a n))
  have b := secure_blocks h
    (fun n => suffixTest (F n) (fits F (ha n)) (t (a n)) (y n) (r n))
    (hc.comp pa ia)
    (fun n => suffix_cost _ _ _ (ht (a n)) _ _)
  apply b.of_le (fun n => by unfold Binding.advantage; positivity)
  refine Eventually.of_forall fun n => ?_
  rw [at_length F (ha n)]
  exact_mod_cast hy n

theorem one_bit (h : OneWay F) :
    ∃ g : ∀ n, BitGen (level n), OneSize level g ∧ Secure g :=
  ⟨family F,family_size F h.1,family_secure F h⟩

end SSEID.Hill
end
