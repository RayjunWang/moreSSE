import Paper.CutRealize

/-! # Arbitrary finite sequences of signed shears, with all mark actions -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Cuts
open Williams Williams.Action Williams.Subdivision Williams.Rounding
open Decoration Matrix PowerSeries Filter
variable {I J Λ : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {u v a b n k : ℕ} {o : I → Λ} {c : Λ}
  {F G H : ℕ → Matrix (I ⊕ J) (I ⊕ J) ℕ}
  {U V W Z : Matrix I I S}
local notation "M" => Matrix I I ℕ
local notation "B" => Matrix (I ⊕ J) (I ⊕ J) ℕ
variable {A D P : Chart I J}

/-- Inductive closure of valid cuts under composition, either side
and either direction. Parameters a index the monomials of degree a+1. -/
inductive Steps (k : ℕ) : Chart I J → Chart I J → Matrix I I S → Matrix I I S → Prop
  | skip (A : Chart I J) : Steps k A A 1 1
  | row {A D : Chart I J} {a : ℕ} {i j : I} : i ≠ j → k ≤ a → Admits A D (single i j 1) a →
      Steps k A D (transvection i j ((X : S)^(a+1))) 1
  | dual {A D : Chart I J} {U V : Matrix I I S} : Steps k A D U V → Steps k A.turn D.turn Vᵀ Uᵀ
  | rev {A D : Chart I J} {U V W Z : Matrix I I S} : Steps k A D U V → W*U = 1 → V*Z = 1 → Steps k D A W Z
  | join {A D P : Chart I J} {U V W Z : Matrix I I S} : Steps k A D U V → Steps k D P W Z → Steps k A P (W*U) (V*Z)

/-- Lemma 2.2. The same sufficiently large cut works for the whole
sequence. Only the left multipliers act on the marked columns. -/
theorem realize (s : Steps k A D U V) :
    ∀ᶠ n : ℕ in atTop, Carried k o c (cut A n n) (cut D n n) U V := by
  induction s with
  | skip t => exact Eventually.of_forall fun _ => .id (cut_finite _ _ _)
  | row e h p => exact one_row e h p
  | dual _ ih =>
    filter_upwards [ih] with n p
    simpa only [cut_flip] using p.dual
  | rev _ l r ih => exact ih.mono fun _ h => h.back l r
  | join _ _ ih gh =>
    filter_upwards [ih,gh] with n p q
    exact p.join q

theorem on_marks (s : Steps k A D U V) :
    ∀ᶠ n : ℕ in atTop, ∀ (x : Expansion (cut A n n)) (y : Expansion (cut D n n)),
      Tracks x.graph y.graph (first _ _ * first I J) (first _ _ * first I J) U :=
  (realize (o:=fun _ => ()) (c:=()) s).mono (fun _ h => h.tracks)

theorem equivalent (s : Steps k A D U V) :
    ∀ᶠ n : ℕ in atTop, ∀ (x : Expansion (cut A n n)) (y : Expansion (cut D n n)),
      Subdivision.SSE x.graph y.graph :=
  (on_marks s).mono (fun _ h x y => (h x y).sse)

end WilliamsSSE.Paper.Cuts
end
