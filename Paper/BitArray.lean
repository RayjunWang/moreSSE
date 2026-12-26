import Paper.BinaryLayout

/-!
# Binary vectors and Toeplitz multiplication
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit
open Rates Binding Codec Protocol
open scoped Classical

def bits2 (w : ℕ → ℕ) : Ports (fun n => Vec (w n)) :=
  arr (fun n => Fin (w n)) (rz fun _ => 1)

theorem only_digit (a : ZMod 2) (j : Fin 1) : residue 1 a j = a := by
  have h : ∀ (z : ZMod 2) (i : Fin 1), residue 1 z i = z := by decide
  exact h a j

theorem bit_layout (w : ℕ → ℕ) (n : ℕ) :
    Layout (bits2 w n) (Equiv.refl (Vec (w n))) := by
  constructor
  · intro i
    have he : (fun x : ZMod (2^1) => bit x) ∈ rz (fun _ => 1) 0 := by
      simpa only [only_digit] using (residue_layout 1).1 0
    exact Set.mem_iUnion.mpr ⟨i,_,he,rfl⟩
  · intro _ hw
    obtain ⟨i,u,hu,rfl⟩ := Set.mem_iUnion.mp hw
    rcases (residue_layout 1).2 u hu with ⟨b,rfl⟩|⟨j,hj⟩
    · exact .inl ⟨b,rfl⟩
    · simp only [only_digit] at hj
      rw [hj]
      exact .inr ⟨i,rfl⟩

variable {A : ℕ → Type} {S : Ports A} {w v : ℕ → ℕ}
variable {u t : ∀ n, A n → Vec (w n)}

theorem Gets.rawBits (h : Gets S (raw w) u) : Gets S (bits2 w) u :=
  deserialize (bit_layout w) h

theorem Gets.fromBits (h : Gets S (bits2 w) u) : Gets S (raw w) u :=
  serialize (bit_layout w) h

theorem Gets.rawAt (h : Gets S (raw w) u) (i : ∀ n, Fin (w n)) :
    Gets S (rz (fun _ => 1)) (fun n x => u n x (i n)) :=
  h.rawBits.item i

theorem Gets.rawPlus (hw : Poly w) [∀ n, Nonempty (Fin (w n))]
    (h : Gets S (raw w) u) (k : Gets S (raw w) t) :
    Gets S (raw w) (fun n x => u n x + t n x) :=
  (plus (poly_const 1) (poly_fin hw) h.rawBits k.rawBits).fromBits

theorem Gets.rawEq (hw : Poly w) [∀ n, Nonempty (Fin (w n))]
    (h : Gets S (raw w) u) (k : Gets S (raw w) t) :
    Test S (fun n x => u n x = t n x) :=
  same (poly_const 1) (poly_fin hw) h.rawBits k.rawBits

theorem Gets.toeplitz (hw : Poly w) (hv : Poly v)
    [∀ n, Nonempty (Fin (w n))] [∀ n, Nonempty (Fin (v n))]
    {D : ∀ n, A n → Vec (v n+w n-1)}
    (hD : Gets S (raw (fun n => v n+w n-1)) D)
    (hu : Gets S (raw w) u) :
    Gets S (raw v) (fun n x => toe (D n x) (u n x)) := by
  apply fromBits
  apply array (poly_fin hv)
  intro i
  unfold toe
  apply rsum (poly_const 1) (poly_fin hw)
  intro j
  exact rmul (poly_const 1) (hD.rawAt fun n => tap (i n) (j n)) (hu.rawAt j)

scoped instance kNe (p : Params) : NeZero p.k :=
  ⟨by have := p.view_pos; unfold Params.k; omega⟩
scoped instance viewNe (p : Params) : NeZero p.viewBits := ⟨p.view_pos.ne'⟩

def seed (p : ℕ → Params) := raw (fun n => (p n).tau)
def pad (p : ℕ → Params) := raw (fun n => (p n).k)
def vs (p : ℕ → Params) := raw (fun n => (p n).k + (p n).viewBits - 1)
def GenSize (p : ℕ → Params) (G : ∀ n, Generator (p n)) : Prop :=
  Gets (seed p) (pad p) G

variable {p : ℕ → Params} {G : ∀ n, Generator (p n)}
variable {D : ∀ n, A n → VerifierString (p n)} {z : ∀ n, A n → View (p n)}
variable {s : ∀ n, A n → Protocol.Seed (p n)}

theorem Gets.toeView (hp : Scale p) (hD : Gets S (vs p) D) (hz : Gets S (view p) z) :
    Gets S (pad p) (fun n x => toe (D n x) (Codec.view (p n) (z n x))) :=
  toeplitz hp.view hp.k hD (serialize (view_layout p) hz)

theorem Gets.commit (hp : Scale p) (hG : GenSize p G)
    (hD : Gets S (vs p) D) (hz : Gets S (view p) z) (hs : Gets S (seed p) s) :
    Gets S (pad p) (fun n x => commitment (p n) (G n) (D n x) (z n x) (s n x)) :=
  rawPlus hp.k (Gets.comp hG hs) (toeView hp hD hz)

end SSEID.Circuit
end
