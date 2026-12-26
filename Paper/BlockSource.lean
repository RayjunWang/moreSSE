import Paper.Smoothed
import Paper.ConditionalBit

/-! # The public random matrices and the block generator -/
set_option autoImplicit false
noncomputable section
namespace SSEID.Hill
open Game Binding Finset
open scoped Classical
variable {X Y U V J : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V] [Fintype J]
   {m n k d t : ℕ}
variable (f : Vec n → Vec n)

abbrev Masks (n : ℕ) := Stage n → Rows n
abbrev Strip (n : ℕ) := Vec (trials (n+3))
abbrev HeadSeed := Mask (trials (n+3)*n) (initialWidth f)
abbrev CoreSeed (i : Stage n) := Mask (trials (n+3)) (laterWidth f i)
abbrev AllSeed := ∀ i : Stage n, CoreSeed f i
abbrev Chunks := ∀ i : Stage n, Vec (laterWidth f i)
abbrev Aux := Masks n × HeadSeed f × AllSeed f
abbrev Seed := Rows n × Aux f
abbrev Data := Vec (initialWidth f) × Chunks f
abbrev Public := Aux f × Data f

def firstRaw (x : Rows n) := Codec.fields (trials (n+3)) (Equiv.refl _) (f ∘ x)
def rawBit (x r : Rows n) : Strip n := fun j => inner (x j) (r j)
def idealBit (i : Stage n) (x r : Rows n) (b : Strip n) : Strip n :=
  fun j => ideal f i (x j) (rawBit x r j) (b j)
def head (D : HeadSeed f) (x : Rows n) : Vec (initialWidth f) := toe D (firstRaw f x)
def later (i : Stage n) (D : CoreSeed f i) (v : Strip n) : Vec (laterWidth f i) := toe D v

def generate (z : Seed f) : Public f :=
  (z.2,head f z.2.2.1 z.1,fun i => later f i (z.2.2.2 i) (rawBit z.1 (z.2.1 i)))

theorem first_probability (x : Rows n) :
    Atom (firstRaw f) x ≤ 1 / (2:ℚ)^(∑ j, first f (x j)) := by
  have eq : Atom (firstRaw f) x = Atom (fun x : Rows n => fun j => f (x j)) x := by
    simp only [Atom,firstRaw,Equiv.apply_eq_iff_eq]
    rfl
  rw [eq]
  exact tensor (fun _ => f) x (fun j => first f (x j)) (fun j => first_atom f (x j)) le_rfl

theorem later_probability (i : Stage n) (x r : Rows n) (b : Strip n) :
    Atom (idealBit f i x r) b ≤ 1 / (2:ℚ)^(∑ j, more f i (x j)) :=
  tensor (fun j => ideal f i (x j) (rawBit x r j)) b (fun j => more f i (x j))
    (fun _ => ideal_atom _ _ _ _ _) le_rfl

theorem first_gap (T : HeadSeed f → Vec (initialWidth f) → ℚ) (t : ∀ D, test (T D)) :
    |avg (fun D => avg (fun x => T D (head f D x))) - avg (fun D => avg (T D))| ≤
      slackError (n+3) :=
  smoothed (first f) (n+3) (firstRaw f) (by omega)
    (fun _ => (Nat.sub_le _ _).trans (by omega)) (first_probability f) T t

theorem later_gap (i : Stage n) (r : Rows n)
    (T : Rows n → CoreSeed f i → Vec (laterWidth f i) → ℚ) (t : ∀ x D, test (T x D)) :
    |avg (fun x => avg (fun D => avg (fun b => T x D (later f i D (idealBit f i x r b))))) -
      avg (fun x => avg (fun D => avg (T x D)))| ≤ slackError (n+3) :=
  smoothed_with_info (more f i) (n+3) (fun x => idealBit f i x r) (by omega)
    (fun x => (more_le f i x).trans (by omega)) (fun x => later_probability f i x r) T t

end SSEID.Hill
end
