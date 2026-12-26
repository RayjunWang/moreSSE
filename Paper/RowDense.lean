import Paper.RowCheck

/-! # Exact integer summands and their separate parities -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.RowTest
open Williams.StationaryTriangles Williams.PositiveDelay
open WilliamsSSE.Signed Matrix Finset
open LowPeriods
variable {m n k l : ℕ}

def dense (M : Rect m n) : Rows :=
  (List.finRange m).map fun i =>
    (List.finRange n).filterMap fun j =>
      if M i j = 0 then none else some (j.val,M i j)

def integrity (M : Rect m n) : Bool :=
  within n (dense M) && proper (dense M) && matchEntries (matrix m n (dense M)) M

noncomputable def terms (M : Rect m n) (N : Rect n m) : Triple := (krA M N,krB M N,krC M N)
def parity (t : Triple) : Triple := (t.1%2,t.2.1%2,t.2.2%2)

def tallyThree (M : Rect m n) (N : Rect n m) : Triple := krReader.eval m (dense M) (dense N)

theorem terms_eq {M : Rect m n} {N : Rect n m}
    (h : (integrity M && integrity N) = true) : terms M N = tallyThree M N := by
  simp only [integrity,Bool.and_eq_true] at h
  have a : terms (matrix m n (dense M)) (matrix n m (dense N)) = tallyThree M N :=
    krReader.sound h.1.1.1 h.2.1.1 h.1.1.2
  rwa [agree h.1.2,agree h.2.2] at a

theorem exact_terms {M : Rect m n} {N : Rect n m} {t : Triple}
    (h : (integrity M && integrity N) = true) (u : tallyThree M N = t) : terms M N = t :=
  (terms_eq h).trans u

theorem exact_bits {M : Rect m n} {N : Rect n m} {t : Triple}
    (h : (integrity M && integrity N) = true) (u : parity (tallyThree M N) = t) :
    parity (terms M N) = t :=
  (congrArg parity (terms_eq h)).trans u

end WilliamsSSE.Paper.RowTest
end
