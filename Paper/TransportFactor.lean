import Paper.TransportMoves

/-! # Constant rectangular moves on a finite list of duration counts -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Transport
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open Williams.Congruence Williams.Congruence.Slots WilliamsSSE.Bridge
open Williams.StationaryTriangles Layers SchurLift
variable {n N k K : ℕ} {e : Fin n ↪ ℕ} {h : 0 < N}
  {M : Type} [AddCommGroup M] [Module Z M]
  {P Q D : Matrix (Fin n) (Fin n) Z} {a b c : Fin n → M}
  {U V W : St (RingAt N)} {v w : SG.Vector N}
open Matrix Finset
variable {m d l : ℕ} {X : Fin m ↪ Fin n} {Y : Fin d ↪ Fin n}
  {T : Fin l ↪ Fin n} {R : Type} [CommRing R]
variable {A : Matrix (Fin m) (Fin d) ℤ} {C : Matrix (Fin d) (Fin m) ℤ}
  {a₀ : Fin m → M} {b₀ : Fin d → M}
variable {B : Matrix (Fin m) (Fin m) ℤ} {F : Matrix (Fin d) (Fin d) ℤ}
  {G : Matrix (Fin l) (Fin l) ℤ} {c₀ : Fin l → M} {z z' : SG.Vector N}

open Signed Williams.Components Williams.PositiveDelay Williams.Rounding Williams.Crossing
open Williams.Subdivision Williams.Action Williams.Rounding.Hub
open Filter WilliamsSSE.Delay
variable {E : Mat m m} {J : Mat d d}
variable {i j p q : Fin n} {L : Matrix (Fin n) (Fin n) Z} {x y : Z}
open Scan
variable {s t : List (Fin n)} {f : Vec (RingAt N)}
  {Y₁ Y₂ : Table (RingAt N)}
open TriangleSymbol
variable {l₁ l₂ r₁ r₂ : St (RingAt N)} {α β γ : ℕ}
variable {A₀ D₀ : Mat n n} {F₀ F₁ F₂ : ℕ → Mat n n}
  {B₀ B₁ B₂ : Matrix (Fin n) (Fin n) Z}

def leftSide (t : Expansion F₀) (A : Mat n n) (f : ∀ d, F₁ d=A*F₀ d) :
    Expansion F₁ where
  R := t.R
  C := A*t.C
  B := t.B
  N := t.N
  nil := t.nil
  coeff d := by rw [f,t.coeff];simp only [Matrix.mul_assoc]

def rightSide (t : Expansion F₀) (A : Mat n n) (g : ∀ d, F₂ d=F₀ d*A) :
    Expansion F₂ where
  R := t.R
  C := t.C
  B := t.B*A
  N := t.N
  nil := t.nil
  coeff d := by rw [g,t.coeff,Matrix.mul_assoc]

theorem weighted_move (t : Expansion F₀) (A : Mat n n) (f : ∀ d, F₁ d=A*F₀ d)
    (g : ∀ d, F₂ d=F₀ d*A) :
    ∃ U, Action.Word (leftSide t A f).graph (rightSide t A g).graph U ∧
      U * Action.first _ _=Action.first _ _ * A := by
  let U := fromBlocks A (0 : Matrix (Fin n) t.R ℕ) (0 : Matrix t.R (Fin n) ℕ)
    (1 : Matrix t.R t.R ℕ)
  let V := fromBlocks (F₀ 0) t.C t.B t.N
  refine ⟨U,Action.Word.step U V ?_ ?_,?_⟩
  · simp [U,V,Expansion.graph,leftSide,fromBlocks_multiply,f]
  · simp [U,V,Expansion.graph,rightSide,fromBlocks_multiply,g]
  change U * Action.first (Fin n) t.R=Action.first (Fin n) t.R * A
  simp [U,Action.first,blocks_vcat,v_mul]

theorem Access.expand_at (p : Access E a₀ P a) (t : Expansion (code (castM P))) :
    ∃ y, Route E t.graph a₀ y ∧ seeds y=a := by
  obtain ⟨s,x,w,rfl⟩ := p.marked
  have u := match_expansions t s
  have h : Action.Tracks t.graph s.graph (Action.first _ _) (Action.first _ _)
      (castM (1 : Matrix (Fin n) (Fin n) Z)) := by rw [cast_one];exact u
  obtain ⟨y,r,z⟩ := Phase.tracks_route t s (w.model p.start) h
  rw [cols_id] at z
  exact ⟨y,w.join r,z⟩

theorem Access.factor (p : Access E a₀ P a) (q : Valid (castM Q)) (A : Mat n n)
    (w : FiniteList F₀) (f : ∀ d, code (castM P) d=A*F₀ d)
    (g : ∀ d, code (castM Q) d=F₀ d*A) :
    Access E a₀ Q (Marks.cols a (cm (ints A))) := by
  obtain ⟨t⟩ := expand w
  obtain ⟨U,u,b⟩ := weighted_move t A f g
  obtain ⟨y,r,k⟩ := p.expand_at (leftSide t A f)
  refine ⟨p.start,q,rightSide t A g,_,r.join (Route.forward y u),?_⟩
  rw [← k,seeds,seeds,← cols_mul,← cm_mul,← ints_mul,b,ints_mul,cm_mul,cols_mul]

end WilliamsSSE.Paper.Transport
end
