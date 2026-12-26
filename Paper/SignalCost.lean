import Paper.BitArray
import Paper.InnerBit

/-! # Bitwise circuit estimates permitting vectors of length zero -/
set_option autoImplicit false
noncomputable section
namespace SSEID.Hill
open Game Binding Circuit Rates Finset
open scoped Classical
variable {X Y Z J : Type} {m n k d a b c : ℕ} {S : Code X}

def Signal (S : Code X) (c : ℕ) (f : X → B) :=
  Builds S (single (fun x => bit (f x))) c
def Bus (S : Code X) (c : ℕ) (f : X → Vec n) :=
  ∀ i, Signal S c (fun x => f x i)
def Out (S : Code X) (c : ℕ) (T : Code Y) (f : X → Y) :=
  ∀ w ∈ T, Builds S (single (w ∘ f)) c

theorem Signal.fixed (S : Code X) (x : B) : Signal S c (fun _ => x) :=
  (Builds.const _).bound (Nat.zero_le _)

theorem Signal.bound {f : X → B} (p : Signal S c f) (q : c ≤ d) : Signal S d f :=
  Builds.bound p q

theorem Signal.apply₂ {f g : X → B} (u : B → B → B) (p : Signal S c f) (q : Signal S d g) :
    Signal S (c+d+1) (fun x => u (f x) (g x)) := by
  let decode := fun b : Bool => if b then (1:B) else 0
  have h : ∀ x : B, decode (bit x) = x := by decide
  have r := Builds.gate (fun x y => bit (u (decode x) (decode y))) p q
  simpa only [h,Signal] using r

theorem Signal.total (v : J → X → B) (h : ∀ j, Signal S c (v j)) (s : Finset J) :
    Signal S (s.card*(c+1)) (fun x => ∑ i ∈ s, v i x) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact fixed _ _
  | @insert i s hi ih =>
    simp only [sum_insert hi,card_insert_of_notMem hi]
    apply (apply₂ (· + ·) (h i) ih).bound
    rw [Nat.add_mul,one_mul]
    omega

theorem Bus.fixed (S : Code X) (x : Vec n) : Bus S c (fun _ => x) :=
  fun _ => Signal.fixed _ _

theorem Bus.input (n : ℕ) : Bus (coord n) 0 id :=
  fun i => Builds.given (Set.singleton_subset_iff.mpr ⟨i,rfl⟩)

theorem Bus.bound {f : X → Vec n} (p : Bus S c f) (q : c ≤ d) : Bus S d f :=
  fun i => (p i).bound q

theorem Bus.out {f : X → Vec n} (p : Bus S c f) : Out S c (coord n) f := by
  rintro _ ⟨i,rfl⟩
  exact p i

theorem Out.bus {f : X → Vec n} (p : Out S c (coord n) f) : Bus S c f :=
  fun i => p _ ⟨i,rfl⟩

theorem Bus.bundle {f : X → Vec n} (p : Bus S c f) :
    Builds S (read f (coord n)) (n*c) := by
  have h := Builds.all (fun i : Fin n => single (fun x => bit (f x i))) c p
  rw [Fintype.card_fin] at h
  apply h.out
  rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
  exact Set.mem_iUnion.mpr ⟨i,rfl⟩

end SSEID.Hill
end
