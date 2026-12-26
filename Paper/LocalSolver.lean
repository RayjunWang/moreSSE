import Paper.LocalLinks

/-! # Deciding localized isomorphism and computing its automorphism generators -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Local
open Matrix Forms WilliamsSSE.Paper.Routes
variable {s n N H K g d δ : ℕ} {w : Option (Fin s) → ℤ}
  {X Y Z : Tuple (Option (Fin s)) n} {P Q : Mat n}

def findIso (w : Option (Fin s) → ℤ) (d g : ℕ) (X Y : Tuple (Option (Fin s)) n) :=
  route (links w d n (total n (limit s n g) d (inputHeight X Y))) X Y

def generateAut (w : Option (Fin s) → ℤ) (d g : ℕ) (X : Tuple (Option (Fin s)) n) :=
  generators (links w d n (total n (limit s n g) d (inputHeight X X))) X

def Isomorphic (w : Option (Fin s) → ℤ) (X Y : Tuple (Option (Fin s)) n) : Prop :=
  ∃ P Q, Iso w X Y P Q

theorem witness (h : findIso w d g X Y = some (P,Q)) : Iso w X Y P Q := read (sound h)

theorem isomorphism (p : Captured w d (limit s n g) X) :
    (∃ a, findIso w d g X Y = some a) ↔ Isomorphic w X Y := by
  obtain ⟨_,v,u⟩ := inputHeight_size X Y
  exact ⟨fun ⟨a,h⟩ => ⟨_,_,read (sound h)⟩,fun ⟨_,_,h⟩ =>
    complete (trail ((cleared p v u).mp h))⟩

theorem automorphisms (p : Captured w d (limit s n g) X) :
    P ∈ Submonoid.closure {B | B ∈ generateAut w d g X} ↔ ∃ Q, Iso w X X P Q := by
  obtain ⟨_,v,u⟩ := inputHeight_size X X
  change P ∈ generated (links w d n (total n (limit s n g) d (inputHeight X X))) X ↔ _
  rw [Routes.span (reversible ..)]
  exact ⟨fun ⟨Q,h⟩ => ⟨Q,read h⟩,fun ⟨Q,h⟩ => ⟨Q,trail ((cleared p v u).mp h)⟩⟩

end WilliamsSSE.Paper.Local
