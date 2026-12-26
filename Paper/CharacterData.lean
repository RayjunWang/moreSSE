import Paper.CharacterChoice

/-!
# Finite input for one stationary isomorphism and one requested period
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.CharacterAlgorithm
open Primrec Williams.StationaryTriangles Williams.PositiveDelay
open WilliamsSSE.Signed WilliamsSSE.Characters
variable {α : Type} [Primcodable α]

/-- Two square codes, two signed rectangles, their common lag, and the level
of the first rectangle.  The first rectangle represents the inverse map. -/
abbrev Presentation := Code × Code × Digits × Digits × ℕ × ℕ
abbrev Request := Presentation × ℕ
abbrev Guess := ℕ × ℕ × Digits

def rows (p : Presentation) := p.1.1
def cols (p : Presentation) := p.2.1.1
def src (p : Presentation) : Mat (rows p) (rows p) := (WilliamsSSE.decode p.1).2
def dst (p : Presentation) : Mat (cols p) (cols p) := (WilliamsSSE.decode p.2.1).2
def left (p : Presentation) := read (rows p) (cols p) p.2.2.1
def right (p : Presentation) := read (cols p) (rows p) p.2.2.2.1
def lag (p : Presentation) := p.2.2.2.2.1
def level (p : Presentation) := p.2.2.2.2.2

def Valid (p : Presentation) : Prop :=
  Williams.PositiveDelay.Signed (ints (src p)) (ints (dst p)) (left p) (right p) (lag p)

theorem rows_prim : Primrec rows := fst.comp fst
theorem cols_prim : Primrec cols := fst.comp (fst.comp snd)
theorem lag_prim : Primrec lag := fst.comp (snd.comp (snd.comp (snd.comp snd)))
theorem level_prim : Primrec level := snd.comp (snd.comp (snd.comp (snd.comp snd)))

theorem src_eff : Effective (m := rows) (n := rows) src :=
  Effective.rect rows rows_prim (snd.comp fst)
theorem dst_eff : Effective (m := cols) (n := cols) dst :=
  Effective.rect cols cols_prim (snd.comp (fst.comp snd))

theorem left_eff : ZEffective (m := rows) (n := cols) left :=
  ZEffective.digits rows cols_prim (fst.comp (snd.comp snd))
theorem right_eff : ZEffective (m := cols) (n := rows) right :=
  ZEffective.digits cols rows_prim (fst.comp (snd.comp (snd.comp snd)))

end WilliamsSSE.Paper.CharacterAlgorithm
end
