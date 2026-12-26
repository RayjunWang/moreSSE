import Paper.Prefix

/-!
# Reduction with fixed advice and independently uniform finite tapes

The word-producing family has no slot or prefix advice. The two loss
terms are charged to tests that use an advised slot and a bit prefix.
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Protocol
open Game Binding Codec Stretch Rates Adversary
open scoped Classical
variable {p : Params} {s : ℕ} {R : Type}

def probTest [Fintype R] (f : Vec (p.tau+1) → R → Bool) : Single p :=
  fun x => avg fun r => hit (f x r = true)

def Attempt.block (E : Attempt p) (g : BitGen p) (a : E.Advice s) (bs : List (Vec 1)) :=
  inject g bs (E.sampleTest (generator p g) a ∘ rearrange p)

def Learning.block (E : Learning p) (g : BitGen p) (F : Option E.A → R → Bool)
    (a : E.Advice s) (bs : List (Vec 1)) :=
  inject g bs (E.sampleTest (generator p g) F a ∘ rearrange p)

theorem Attempt.block_law (E : Attempt p) (g : BitGen p) (a : E.Advice s) (U : Single p)
    (h : Focus g (extra p) (E.localTest (generator p g) s a ∘ rearrange p) U) :
    ∃ bs : List (Vec 1), bs.length ≤ extra p ∧
      probTest (p:=p) (E.block g a bs) = U := by
  obtain ⟨bs,hb,hf⟩ := realizes_bool g h
    (E.sampleTest (generator p g) a ∘ rearrange p)
    (fun y => E.test_law _ _ (rearrange p y))
  exact ⟨bs,hb,funext hf⟩

theorem Learning.block_law (E : Learning p) (g : BitGen p) [Fintype R]
    (F : Option E.A → R → Bool) (hF : respect F E.T E.fail) (a : E.Advice s) (U : Single p)
    (h : Focus g (extra p) (E.localTest (generator p g) s a ∘ rearrange p) U) :
    ∃ bs : List (Vec 1), bs.length ≤ extra p ∧
      probTest (p:=p) (E.block g F a bs) = U := by
  obtain ⟨bs,hb,hf⟩ := realizes_bool g h
    (E.sampleTest (generator p g) F a ∘ rearrange p)
    (fun y => E.test_law _ F hF _ (rearrange p y))
  exact ⟨bs,hb,funext hf⟩

section
variable (g : ∀ n, BitGen (level n)) {m : ℕ → ℕ}
local notation "GG" => (fun n => generator (level n) (g n))

theorem identify (E : ∀ n, Attempt (level n)) (hm : Poly m) :
    ∃ (a : ∀ n, (E n).Advice (m n)) (bs : ℕ → List (Vec 1)),
      (∀ n, (bs n).length ≤ extra (level n)) ∧
      (Negligible (fun n => (publicSuccess (level n)
        ((E n).C.wordProcedure (GG n) (m n) (E n).init) : ℝ)) →
      Negligible (fun n => (advantage (g n) (probTest (p:=level n)
        ((E n).block (g n) (a n) (bs n))) : ℝ)) →
      Negligible (fun n => ((E n).win (GG n) (m n) : ℝ))) := by
  obtain ⟨a,U,h,_,hred⟩ := active_reduction g E hm
  choose bs hb he using fun n => (E n).block_law (g n) (a n) (U n) (h n)
  refine ⟨a,bs,hb,fun hw hg => ?_⟩
  simp only [public_law] at hw
  simp only [he] at hg
  by_contra hn
  exact (hred hn).elim (fun h => h hw) (fun h => h hg)

theorem privacy (E : ∀ n, Learning (level n)) (hm : Poly m) {B : ℕ → Type}
    [∀ n, Fintype (B n)] (F : ∀ n, Option (E n).A → B n → Bool)
    (hF : ∀ n, respect (F n) (E n).T (E n).fail) :
    ∃ (a : ∀ n, (E n).Advice (m n)) (bs : ℕ → List (Vec 1)),
      (∀ n, (bs n).length ≤ extra (level n)) ∧
      (Negligible (fun n => (advantage (g n) (probTest (p:=level n)
        ((E n).block (g n) (F n) (a n) (bs n))) : ℝ)) →
      Negligible (fun n => ((E n).diff (GG n) (m n) : ℝ))) := by
  obtain ⟨a,U,h,_,hred⟩ := learning_reduction g E hm
  choose bs hb he using fun n => (E n).block_law (g n) (F n) (hF n) (a n) (U n) (h n)
  refine ⟨a,bs,hb,fun hg => hred ?_⟩
  simpa only [he] using hg

end
end SSEID.Protocol
end
