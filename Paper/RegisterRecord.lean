import Paper.RegisterModulus

/-! # Decoding candidate pairs of half-edges -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset
variable {r m k d : X → ℕ} {I J : X → Type}
variable {N : X → ℕ} {F H : ∀ x, SG.Vector (N x)} {S : X → Prop}
open Williams.StationaryTriangles WilliamsSSE.LocalTest Counting
variable {P : ∀ x, Rect (m x) (n x)} {Q : ∀ x, Rect (n x) (m x)}

def record (N m n : ℕ) : Numbers (Record N m n) :=
  (Numbers.fin m).pair ((Numbers.fin m).pair ((Numbers.fin n).pair
    ((Numbers.fin (2^bits N)).pair (Numbers.fin (2^bits N)))))

variable {z : ∀ x, Record (N x) (m x) (n x)}

theorem Can.records (s : Can Γ m) (t : Can Γ n) (p : Can Γ N) (r : Short Γ N) :
    Can Γ (fun x => (record (N x) (m x) (n x)).size) :=
  let h := p.recordWidth r
  s.mul (s.mul (t.mul (h.mul h)))

structure Fields (Γ : View X) {N m n : X → ℕ}
    (z : ∀ x, Record (N x) (m x) (n x)) : Prop where
  src : Index Γ (fun x => (z x).1)
  dst : Index Γ (fun x => (z x).2.1)
  mid : Index Γ (fun x => (z x).2.2.1)
  fst : Index Γ (fun x => (z x).2.2.2.1)
  snd : Index Γ (fun x => (z x).2.2.2.2)

theorem Named.fields (q : Named Γ (fun x => record (N x) (m x) (n x)) z)
    (s : Can Γ m) (t : Can Γ n) (p : Can Γ N) (r : Short Γ N) : Fields Γ z := by
  unfold record at q
  have h := p.recordWidth r
  obtain ⟨i,u⟩ := q.split (s.mul (t.mul (h.mul h)))
  obtain ⟨j,v⟩ := u.split (t.mul (h.mul h))
  obtain ⟨k,w⟩ := v.split (h.mul h)
  obtain ⟨b,c⟩ := w.split h
  exact ⟨i,j,k,b,c⟩

theorem Fields.valid (f : Fields Γ z) (h : Entries Γ P) (k : Entries Γ Q)
    (p : Can Γ N) (r : Short Γ N) :
    Test Γ fun x => Counting.valid (N x) (P x) (Q x) (z x) :=
  (f.fst.can.read.lt (h.reduce (p.modulus r) f.src f.mid)).and
    (f.snd.can.read.lt (k.reduce (p.modulus r) f.mid f.dst))

theorem Fields.edge (f : Fields Γ z) (h : ∀ x, Counting.valid (N x) (P x) (Q x) (z x)) :
    EdgeKnown Γ (fun x => Counting.read (N x) (P x) (Q x) (z x) (h x)) :=
  ⟨f.src,f.dst,f.mid,f.fst.can,f.snd.can⟩

end WilliamsSSE.Paper.Machine
end
