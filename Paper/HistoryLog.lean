import Paper.HistoryProject

/-!
# A record of each slot, including silence and missing responses
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit.History
open Rates Binding Codec Protocol
open scoped Classical
variable {p : Params} {A B L K : Type}

/-- The first component is the state *before* the slot. In a live slot,
the record contains the header, first message and optional labelled reply.
The outer option is absent exactly on a silent slot. -/
abbrev Row (p : Params) (A : Type) :=
  A × Option (VerifierString p × Message p × Option (Fin 4 × Reply p))

abbrev Update (p : Params) (A L : Type) := L → Row p A → L

def note (v : Node p A) (put : Update p A L) (a : A) (l : L) : Node p (A × L) where
  D := v.D
  ask := v.ask
  next m y := (v.next m y,put l (a,some (v.D,m,y)))

def watch (V : Plan p A) (put : Update p A L) : Plan p (A × L) where
  step x := match V.step x.1 with
    | .inl b => .inl (b,put x.2 (x.1,none))
    | .inr v => .inr (note v put x.1 x.2)

theorem forget (V : Plan p A) (put : Update p A L) :
    Compatible (watch V put) V Prod.fst := by
  rintro ⟨a,l⟩
  simp only [watch]
  cases V.step a <;> rfl

def move (f : L → K) (w : A × L) : A × K := (w.1,f w.2)

theorem change (V : Plan p A) (put : Update p A L) (write : Update p A K)
    (f : L → K) (h : ∀ l r, f (put l r) = write (f l) r) :
    Compatible (watch V put) (watch V write) (move f) := by
  rintro ⟨a,l⟩
  simp only [watch,move]
  cases V.step a with
  | inl b => simp [h,move]
  | inr v => simp [note,post,move,h]

def collect (V : Plan p A) := watch V (fun (l : List (Row p A)) r => r :: l)

theorem received (v : Node p A) (u : Frame p) (a : A) (l : List (Row p A)) :
    (note v (fun h r => r :: h) a l).retain u =
      (v.retain u,(a,some (v.D,u.1,(v.ask u.1).map fun i => (i,u.2))) :: l) := rfl

end SSEID.Circuit.History
end
