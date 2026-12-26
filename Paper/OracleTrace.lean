import Paper.OracleBounds

/-! # Certificates for the value of a signed chain -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Recognize
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open Signed LocalTest Tables Matrix Finset
variable {m n r k d b : ℕ} {A : Mat m m} {B : Mat n n}
  {U : Mat m n} {V : Mat n m}


open Relation
abbrev Move := Node × Digits × Digits
abbrev Walk := List Move

variable (s : MatrixRule (ZMod (b+1))) (n : ℕ)

def link (x : Node) (w : Move) :=
  let y := w.1
  let P := Signed.read x.1 y.1 w.2.1
  let Q := Signed.read y.1 x.1 w.2.2
  Node.square x = P * Q ∧ Node.square y = Q * P ∧ Node.forward n x = P * Node.forward n y ∧
    Node.residue b x = s.cost P Q + Node.residue b y

instance link_dec (x : Node) (w : Move) : Decidable (link s n x w) := by
  unfold link; infer_instance

def follow (x : Node) (w : Walk) : Node :=
  match w with
  | [] => x
  | a::v => follow a.1 v

def legal (x : Node) : Walk → Prop
  | [] => True
  | a::v => link s n x a ∧ legal a.1 v

instance legal_dec (x : Node) (w : Walk) : Decidable (legal s n x w) := by
  induction w generalizing x with
  | nil => rw [legal];infer_instance
  | cons a v ih =>
    letI := ih a.1
    rw [legal];infer_instance

theorem sound (x : Node) (w : Walk) (p : legal s n x w) :
    ReflTransGen (Node.Next s n) x (follow x w) := by
  induction w generalizing x with
  | nil => exact .refl
  | cons a v ih =>
    rw [legal] at p
    exact .head ⟨_,_,p.1⟩ (ih a.1 p.2)

theorem complete {x y : Node} (p : ReflTransGen (Node.Next s n) x y) :
    ∃ w : Walk, legal s n x w ∧ follow x w = y := by
  induction p using ReflTransGen.head_induction_on with
  | refl => exact ⟨[],trivial,rfl⟩
  | @head i j h _ ih =>
    obtain ⟨P,Q,q⟩ := h
    obtain ⟨u,rfl⟩ := Signed.read_onto P
    obtain ⟨v,rfl⟩ := Signed.read_onto Q
    obtain ⟨w,a,t⟩ := ih
    exact ⟨(j,u,v)::w,⟨q,a⟩,t⟩

variable {n : ℕ}

def path (A : Mat m m) (B : Mat n n) (U : Mat m n) (v : ℕ) (w : Walk) :=
  let x : Node := (m,record A,record U,v)
  legal s n x w ∧ follow x w = Node.terminal n (record B)

instance path_dec (A : Mat m m) (B : Mat n n) (U : Mat m n) (v : ℕ) (w : Walk) :
    Decidable (path s A B U v w) := by
  unfold path; infer_instance

theorem signed_iff (A : Mat m m) (B : Mat n n) (U : Mat m n) (v : ℕ) :
    (∃ w, path s A B U v w) ↔ Chain s (ints A) (ints B) (ints U) v := by
  rw [← read_record A,← read_record B,← read_record U,← Node.path_iff]
  constructor
  · rintro ⟨w,h⟩
    exact h.2 ▸ sound s n _ w h.1
  · intro p
    exact complete s n p

end WilliamsSSE.Paper.Recognize
