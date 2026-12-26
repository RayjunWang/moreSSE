import Paper.SmallSystem
import Paper.FactorSeparate

/-! # Separation modulo the observed short-period subgroup -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.SmallGraphs
open Williams WilliamsSSE.Bridge Polynomial
open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Symbols
variable {N n j m k : ℕ} {u v z : Z} {R : Type} [CommRing R]
open Factorial
open Williams.PositiveDelay
variable {i d h : ℕ}

open Matrix Williams.StationaryTriangles
variable {M : Type} [AddCommGroup M] [Module Z M]
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {K : Type} [CommSemiring K]
open Williams.Components hiding drop
open Williams.Subdivision
variable {G : ℕ → Matrix I I ℕ}
variable {S : ℕ → Matrix Slot Slot ℕ} {p : ℕ → ℕ} {V : M2} {f : Z} {s : Slot → Z}
open Williams.Congruence Filter WilliamsSSE.Delay
open WilliamsSSE.Rotation (ids)
variable {a b : SG.Vector N} {H : ℕ}
variable {T : ℕ → Matrix Slot Slot ℕ} {W : M2}

theorem Data.comparison (x : Data m p s S V a) (y : Data m p s T W b)
    (g : Base N m p s f) (t : Subdivision.SSE (front m S) (front m T))
    (ha : Fits H (presentation V s)) (hb : Fits H (presentation W s)) (o : Fin k ≃ Site H Slot) :
    Stack.toll N o (presentation V s) (presentation W s) (marking f s V) (marking f s W)
      ∈ SG.group (scalar m p) N := by
  obtain ⟨A,r,l⟩ := enlarge x.read x.blank ha o
  obtain ⟨B,e,j⟩ := enlarge y.read y.blank hb o
  have u := Calm.numbered (Delay.model ha (recorded g.den x.word.whole_det).1) o
  have v := Calm.numbered (Delay.model hb (recorded g.den y.word.whole_det).1) o
  rw [← l] at u
  rw [← j] at v
  have z := x.price g r u v (r.rev.join (t.join e))
  rw [l,j] at z
  exact z

theorem Data.initial (x : Data m p s S V a) (g : Base N m p s f) :
    Elementary.layer (presentation V s) 0=1 := by
  obtain ⟨h,_,l,d,c⟩ := x.word
  have z := (l.cut 2 fresh (arm_zero d)).low (relative_word h l d c).1
  rw [← relation]
  exact initial_mul (Factorial.initial (Nat.succ_pos _) z) g.start

theorem separate (x : Data m p s S V a) (y : Data m p s T W b)
    (g : Base N m p s f) (t : Subdivision.SSE (front m S) (front m T)) :
    b-a ∈ SG.group (scalar m p) N := by
  obtain ⟨m₀,h₀⟩ := Delay.fits g.start
  obtain ⟨m₁,h₁⟩ := Delay.fits (x.initial g)
  obtain ⟨m₂,h₂⟩ := Delay.fits (y.initial g)
  have u := x.word.toll g.den g.start
  have v := y.word.toll g.den g.start
  obtain ⟨H,⟨l,r⟩,c,e,q⟩ := ((u.and v).and
    ((eventually_ge_atTop m₀).and ((eventually_ge_atTop m₁).and (eventually_ge_atTop m₂)))).exists
  let o := (Fintype.equivFin (Site H Slot)).symm
  have w := Detection.toll_sub N o (h₀.mono c) (h₁.mono e) (h₂.mono q)
    (source_model g.den) (recorded g.den x.word.whole_det).1 (recorded g.den y.word.whole_det).1
  rw [l o,r o] at w
  rw [w,add_sub_cancel_left]
  exact x.comparison y g t (h₁.mono e) (h₂.mono q) o

def numbering (m : ℕ) : Fin ((m+1)*3) ≃ Deck m Slot :=
  ((Equiv.prodCongr (Equiv.refl _) slotNumbers).trans finProdFinEquiv).symm

def larger (m : ℕ) (S : ℕ → Matrix Slot Slot ℕ) : Square :=
  ⟨_,(front m S).submatrix (numbering m) (numbering m)⟩

def smaller (m : ℕ) (p : ℕ → ℕ) : Square := ⟨_,scalar m p⟩

theorem Data.lag_numbered (x : Data m p s S V a) :
    Lag (larger m S).2 (smaller m p).2
      ((incidence m).submatrix (numbering m) (Equiv.refl _))
      ((backward m S).submatrix (Equiv.refl _) (numbering m)) (2*(m+1)) :=
  Corners.lag_change x.lag (numbering m) (Equiv.refl _)

theorem numbered (x : Data m p s S V a) (y : Data m p s T W b)
    (g : Base N m p s f) (t : WilliamsSSE.SSE (larger m S) (larger m T)) :
    b-a ∈ SG.group (scalar m p) N :=
  separate x y g ((reorder (numbering m) (front m S)).join
    (((finite_chain _ _).mp t).join (reorder (numbering m) (front m T)).rev))

end WilliamsSSE.Paper.SmallGraphs
end

