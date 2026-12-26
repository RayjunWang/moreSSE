import Paper.TransportMerge

/-! # The polynomial pair for a split, including every external edge -/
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

def peg (q : Fin n) := Matrix.single q q (1:Z)

theorem minus_one (p q : Fin n) :
    transvection p q (-1:Z)=1-Matrix.single p q (1:Z) := by
  rw [transvection,← Matrix.single_neg,sub_eq_add_neg]

theorem merge_rel (ne : p ≠ q) :
    let D := transvection p q (-1:Z)
    let U := cm (ints (merge p q))
    U*D=1-peg q ∧ D*U=U ∧ U=1-D*peg q := by
  let A := Matrix.single p q (1:Z)
  have t : A*A=0 := Matrix.single_mul_single_of_ne _ _ _ _ ne.symm _
  have d : peg q*A=0 := Matrix.single_mul_single_of_ne _ _ _ _ ne.symm _
  have g : A*peg q=A := by simp [A,peg]
  rw [merge_eq,minus_one]
  change (1-peg q+A)*(1-A)=1-peg q ∧ (1-A)*(1-peg q+A)=1-peg q+A ∧
    1-peg q+A=1-(1-A)*peg q
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.add_mul,Matrix.sub_mul,Matrix.one_mul,
    d,t,sub_zero,add_zero,add_sub_cancel_right,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_add,
    Matrix.mul_sub,Matrix.mul_one,g,t,sub_self,add_zero,sub_zero,Matrix.sub_mul,
    Matrix.one_mul,g]
  exact ⟨rfl,rfl,by abel⟩

theorem merge_identity {S : Type} [Ring S] {F T D U : S}
    (u : U*D=1-F) (v : D*U=U) (w : U=1-D*F) (t : T*F=0) :
    D*(1-U*T)=(1-T*U)*(D*(1+F*T)) := by
  have z : (1-T*U)*D=D-T := by
    rw [_root_.sub_mul,one_mul,mul_assoc,u,mul_sub,mul_one,t,sub_zero]
  rw [mul_sub,mul_one,← mul_assoc,v,← mul_assoc,z,mul_add,mul_one,_root_.sub_mul,
    ← mul_assoc T,t,zero_mul,sub_zero,w,_root_.sub_mul,one_mul,mul_assoc]
  abel

theorem kills_col {T : Matrix (Fin n) (Fin n) Z} (a : ∀ i, T i q=0) :
    T*peg q=0 := by
  ext i j : 1
  by_cases b : j=q
  · subst j;simp [peg,a]
  exact Matrix.mul_single_apply_of_ne _ _ _ _ _ b _

theorem fork_pair (a : EmptySlot P q) (ne : p ≠ q) :
    transvection p q (-1:Z)*P =
    fork P p q x*(transvection p q (-1:Z)*(1+peg q*divideAt P p q x)) := by
  obtain ⟨u,v,w⟩ := merge_rel ne
  have z := merge_identity u v w (kills_col (tail_empty (x:=x) a ne))
  rw [← fork_first a ne,← fork_last,sub_sub_cancel,sub_sub_cancel] at z
  exact z

end WilliamsSSE.Paper.Transport
end
