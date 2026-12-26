import Paper.HeadRegion

/-! # An injective finite record of every frame in the bounded region -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine.Bit.Tapes
open List
variable {Q : Type} {k n s t : ℕ} {D : Program Q k} {p q : Frame Q k} {w : List Bool}

abbrev Record (Q : Type) (k n s : ℕ) :=
  Q × Fin (n+1) × (Fin (k+1) → Fin s × (Fin s → Symbol))

def record (h : Region w s p) (a : Inside s p.work) : Record Q k w.length s :=
  (p.state,⟨p.input.length,Nat.lt_succ_of_le h.suffix.length_le⟩,
    fun i => (⟨(p.work i).pos,a i⟩,fun j => (p.work i).cells j.val))

theorem Tape.eq_of_data {x y : Tape} (h : x.pos = y.pos) (v : x.cells = y.cells) :
    x = y := by
  cases x
  cases y
  exact congr (congrArg Tape.mk h) v

theorem Frame.eq_of_data (h : p.state = q.state) (u : p.input = q.input)
    (v : p.work = q.work) : p = q := by
  cases p
  cases q
  exact congr (congr (congrArg (@Frame.mk Q k) h) u) v

theorem record_injective (h : Region w s p) (g : Region w s q)
    (a : Inside s p.work) (b : Inside s q.work) (e : record h a = record g b) : p = q := by
  obtain ⟨state,sides⟩ := Prod.mk.inj e
  obtain ⟨input,work⟩ := Prod.mk.inj sides
  refine Frame.eq_of_data state (same_suffix h.suffix g.suffix (congrArg Fin.val input)) ?_
  funext i
  obtain ⟨pos,letters⟩ := Prod.mk.inj (congrFun work i)
  refine Tape.eq_of_data (congrArg Fin.val pos) ?_
  funext j
  by_cases y : j < s
  · exact congrFun letters ⟨j,y⟩
  rw [h.unused i j (le_of_not_gt y),g.unused i j (le_of_not_gt y)]

theorem alphabet : Fintype.card Symbol = 4 := by decide

theorem records [Fintype Q] (k n s : ℕ) :
    Fintype.card (Record Q k n s) = Fintype.card Q * (n+1) * (s*4^s)^(k+1) := by
  simp [Record,alphabet,Nat.mul_assoc]

end WilliamsSSE.Paper.Machine.Bit.Tapes
end
