import Paper.PublicPrefix

/-! # Padded one-bit extension and randomized tests -/
set_option autoImplicit false
noncomputable section
namespace SSEID.Hill
open Game Binding Circuit Rates Finset
open scoped Classical
variable {X Y Z J : Type} {m n k d a b c : ℕ} {S : Code X}
open Codec
variable {t : ℕ} {U : Code Y} {V : Code Z}

variable (f : Vec n → Vec n) (h : seedLen f ≤ t)
theorem extend_cost (p : Builds (coord n) (read f (coord n)) c) :
    Builds (coord t) (read (extend f h) (coord (t+1))) ((t+1)*genCost n c) := by
  have i := decode_cost (start_layout f h)
  have g := i.left.through (source_layout f) (generation f p)
  exact (finish_cost f h (g.pair (i.right.bound (Nat.zero_le _)))).bundle

def suffixTest (t₀ : Vec (t+1) → Vec m → Bool)
    (y : Vec (t-seedLen f)) (r : Vec m) (z : Public f) :=
  t₀ (finish f h (z,y)) r

theorem suffix_cost (t₀ : Vec (t+1) → Vec m → Bool)
    (p : Builds (duo (coord (t+1)) (coord m)) (single fun x => t₀ x.1 x.2) c)
    (y : Vec (t-seedLen f)) (r : Vec m) :
    Builds (publicCode f) (single (suffixTest f h t₀ y r)) c := by
  have q := (finish_cost f h ((Out.identity _).pair (Out.constant _ y))).out.pair
    (Out.constant (coord m) r)
  have b := q.call ((Layout.refl _).prod (Layout.refl _)) p
  rw [Nat.mul_zero,zero_add] at b
  exact b

theorem suffix_select (T : Vec (t+1) → ℚ) :
    ∃ y : Vec (t-seedLen f), Binding.advantage (extend f h) T ≤
      |avg (fun z => T (finish f h (generate f z,y))) - avg (fun z => T (finish f h (z,y)))| := by
  have q : avg (fun x => T (extend f h x)) =
      avg (fun z : Seed f × Vec (t-seedLen f) => T (finish f h (generate f z.1,z.2))) :=
    avg_equiv (start f h) _ (fun z => T (finish f h (generate f z.1,z.2)))
      (fun _ => rfl)
  unfold Binding.advantage
  rw [q,← finish_uniform f h T,avg_pair,avg_pair (fun z => T (finish f h z)),avg_swap,
    avg_swap (fun x y => T (finish f h (x,y))),← avg_sub]
  exact avg_exists_abs _

theorem test_select (t₀ : Vec (t+1) → Vec m → Bool)
    (T : Vec (t+1) → ℚ) (e : ∀ x, avg (fun r => accept (t₀ x r)) = T x) :
    ∃ (y : Vec (t-seedLen f)) (r : Vec m), Binding.advantage (extend f h) T ≤
      gap f (suffixTest f h t₀ y r) := by
  obtain ⟨y,a⟩ := suffix_select f h T
  refine ⟨y,?_⟩
  simp only [← e] at a
  rw [avg_swap,avg_swap (fun z r => accept (t₀ (finish f h (z,y)) r)),← avg_sub] at a
  obtain ⟨r,w⟩ := avg_exists_abs (fun r =>
    avg (fun z => accept (t₀ (finish f h (generate f z,y)) r)) -
    avg (fun z => accept (t₀ (finish f h (z,y)) r)))
  exact ⟨r,a.trans w⟩

end SSEID.Hill
end
