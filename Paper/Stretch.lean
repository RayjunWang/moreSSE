import Paper.Asymptotic

/-!
# Iterating a one-bit generator

Starting from one bit of stretch, this proof supplies the
stretch needed by the commitments. A distinguishing test can be chosen
by fixing a prefix of bits and evaluating the remaining expansions.
-/
set_option autoImplicit false

namespace SSEID.Stretch
open Binding Game Codec

variable {t : ℕ} (g : Vec t → Vec (t+1))

def cons (m : ℕ) : Vec 1 × Vec m ≃ Vec (m+1) :=
  castWidth (join (Equiv.refl _) (Equiv.refl _)) (Nat.add_comm _ _)

def expand : (r : ℕ) → Vec t → Vec (t+r)
  | 0 => id
  | r+1 => fun a =>
    let z := (cons t).symm (g a)
    cons (t+r) (z.1, expand r z.2)

def nextBlock (r : ℕ) (z : Vec (t+1)) : Vec (t+(r+1)) :=
  cons (t+r) (((cons t).symm z).1,expand g r ((cons t).symm z).2)

/-- A test on one expansion specified by a prefix and a suffix length.
Only the case of zero expansions uses the trivial test. -/
inductive Focus :
    (r : ℕ) → (Vec (t+r) → ℚ) → (Vec (t+1) → ℚ) → Prop
  | empty (T : Vec t → ℚ) : Focus 0 T (fun _ => 0)
  | here (r : ℕ) (T : Vec (t+(r+1)) → ℚ) :
      Focus (r+1) T (fun z => T (nextBlock g r z))
  | later (r : ℕ) (T : Vec (t+(r+1)) → ℚ) (U : Vec (t+1) → ℚ) (b : Vec 1)
      (h : Focus r (fun y => T (cons (t+r) (b,y))) U) : Focus (r+1) T U

theorem uniform_cons (m : ℕ) (T : Vec (m+1) → ℚ) :
    avg T = avg (fun b : Vec 1 => avg (fun z : Vec m => T (cons m (b,z)))) := by
  rw [← avg_pair (f:=fun q : Vec 1 × Vec m => T (cons m q))]
  exact (avg_equiv (cons m) _ _ (fun _ => rfl)).symm

private theorem tail_gap (r : ℕ) (T : Vec (t+(r+1)) → ℚ) (c : ℚ)
    (h : ∀ b, advantage (expand g r) (fun y => T (cons (t+r) (b,y))) ≤ c) :
    |avg (fun z => T (nextBlock g r z)) - avg T| ≤ c := by
  rw [uniform_cons t, uniform_cons (t+r) T]
  apply avg_gap
  intro b
  simpa only [nextBlock,Equiv.symm_apply_apply,advantage] using h b

theorem hybrid (r : ℕ) (T : Vec (t+r) → ℚ) (hT : test T) :
    ∃ U : Vec (t+1) → ℚ, Focus g r T U ∧ test U ∧
      advantage (expand g r) T ≤ (r:ℚ) * advantage g U := by
  induction r with
  | zero =>
    refine ⟨fun _ => 0,.empty T,fun _ => ⟨le_rfl,zero_le_one⟩,?_⟩
    simp [advantage,expand]
  | succ r ih =>
    let Q (z : Vec (t+1)) := T (nextBlock g r z)
    let S (b : Vec 1) (y : Vec (t+r)) := T (cons (t+r) (b,y))
    have hall (b : Vec 1) := ih (S b) (fun _ => hT _)
    choose U foc tests hup using hall
    obtain ⟨b,_,hb⟩ := Finset.exists_max_image Finset.univ
      (fun a => advantage g (U a)) Finset.univ_nonempty
    have htail := tail_gap g r T ((r:ℚ) * advantage g (U b)) (fun a =>
      (hup a).trans (mul_le_mul_of_nonneg_left (hb a (Finset.mem_univ a)) (by positivity)))
    have hmain : advantage (expand g (r+1)) T ≤
        advantage g Q + (r:ℚ) * advantage g (U b) :=
      gap_triangle (y:=avg Q) (le_refl (advantage g Q)) htail
    rw [Nat.cast_succ]
    rcases le_total (advantage g Q) (advantage g (U b)) with h|h
    · refine ⟨U b,.later r T _ b (foc b),tests b,hmain.trans ?_⟩
      rw [add_mul,one_mul,add_comm]
      exact add_le_add_right h _
    · refine ⟨Q,.here r T,fun _ => hT _,hmain.trans ?_⟩
      rw [add_mul,one_mul,add_comm]
      exact add_le_add (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg r)) le_rfl

def extra (p : Params) := p.k - p.tau

theorem length (p : Params) : p.tau + extra p = p.k := by
  unfold extra Params.k
  omega

def rearrange (p : Params) : Vec (p.tau + extra p) ≃ Vec p.k :=
  castWidth (Equiv.refl _) (length p)

def generator (p : Params) (f : Vec p.tau → Vec (p.tau+1)) : Protocol.Generator p :=
  fun a => rearrange p (expand f (extra p) a)

theorem pad_gap (p : Params) (f : Vec p.tau → Vec (p.tau+1)) (T : Vec p.k → ℚ)
    (h : test T) :
    ∃ U, Focus f (extra p) (T ∘ rearrange p) U ∧ test U ∧
      advantage (generator p f) T ≤ (extra p : ℚ) * advantage f U := by
  obtain ⟨U,hU,hu,hgap⟩ := hybrid f (extra p) (T ∘ rearrange p) (fun _ => h _)
  refine ⟨U,hU,hu,?_⟩
  unfold advantage at hgap
  rw [avg_equiv (rearrange p) (T ∘ rearrange p) T (fun _ => rfl)] at hgap
  exact hgap

end SSEID.Stretch
