import Paper.BlockLine

/-!
# All legal words of a fixed positive length, including transient words
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy.HigherBlock
open WilliamsSSE.Periods Decoration
open WilliamsSSE.Signed (Mat)
open scoped Classical Fin.CommRing Fin.NatCast
variable {m n k l N : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat k k}

abbrev Stream (A : Mat m m) := ℕ → Arcs A

def Legal (l : ℕ) (w : Stream A) : Prop :=
  ∀ i, i+1 < l → (w i).2.1 = (w (i+1)).1

def Overlap (l : ℕ) (u v : Stream A) : Prop :=
  (u 0).2.1 = (v 0).1 ∧ ∀ i, i+1 < l → u (i+1) = v i

/-- Only positions strictly before the length are read. Completeness
quantifies over finite legal words regardless of extendibility. -/
structure Catalogue (A : Mat m m) (B : Mat n n) (l : ℕ) where
  positive : 0 < l
  word : Fin n → Stream A
  legal : ∀ i, Legal l (word i)
  unique : ∀ i j, (∀ a, a < l → word i a = word j a) → i = j
  covers : ∀ w, Legal l w → ∃ i, ∀ a, a < l → word i a = w a
  adj : ∀ i j, B i j = mark (Overlap l (word i) (word j))

def Line.single (s : Line A B) : Catalogue A B 1 where
  positive := by decide
  word i _ := s.edge i
  legal _ _ h := by omega
  unique i j h := s.edge.injective (h 0 (by decide))
  covers w _ := ⟨s.edge.symm (w 0),fun a ha => by
    rw [show a = 0 by omega]; exact s.edge.apply_symm_apply _⟩
  adj i j := by
    rw [s.adj]
    congr 1
    exact propext ⟨fun h => ⟨h,fun _ e => by omega⟩,fun h => h.1⟩

def Catalogue.origin (w : Catalogue A B l) : Mat m n :=
  Matrix.of fun i j => mark (i = (w.word j 0).1)

end WilliamsSSE.Paper.Conjugacy.HigherBlock
end
