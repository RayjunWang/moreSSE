import Paper.OracleOffer
import Paper.OracleReject

/-! # A terminating search on primitive inputs with a lag pair -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Recognize
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open Signed LocalTest Tables Matrix Finset
variable {m n r k d b : ℕ} {A : Mat m m} {B : Mat n n}
  {U : Mat m n} {V : Mat n m}


abbrev Evidence := Offer ⊕ Warning

def ticket (i : ℕ) : Evidence :=
  (Encodable.decode (α:=Evidence) i).getD (.inl (0,[]))

def accepted (A : Mat m m) (B : Mat n n) (U : Mat m n) : Evidence → Prop
  | .inl p => offers A B U p
  | .inr q => blocks A B U q

instance ticketDec (A : Mat m m) (B : Mat n n) (U : Mat m n) (i : ℕ) :
    Decidable (accepted A B U (ticket i)) := by
  cases ticket i <;> rw [accepted] <;> infer_instance

theorem exists_proof (x : PrimitiveGraph A) (y : PrimitiveGraph B) (p : Lag A B U V k) :
    ∃ v, accepted A B U v := by
  by_cases h : Realizes A B U
  · obtain ⟨u,t⟩ := offers_iff.mpr h
    exact ⟨.inl u,t⟩
  obtain ⟨w,q⟩ := bad_blocks (A:=A) (B:=B) (U:=U) ⟨x,y,⟨V,k,p⟩,h⟩
  exact ⟨.inr w,q⟩

theorem valid_ticket (x : PrimitiveGraph A) (y : PrimitiveGraph B) (p : Lag A B U V k) :
    ∃ i, accepted A B U (ticket i) := by
  obtain ⟨v,h⟩ := exists_proof x y p
  exact ⟨Encodable.encode v,by simpa [ticket,Encodable.encodek] using h⟩

def primitive (A : Mat m m) (B : Mat n n) (U : Mat m n)
    (x : PrimitiveGraph A) (y : PrimitiveGraph B) (p : Lag A B U V k) : Bool :=
  (ticket (Nat.find (valid_ticket x y p))).isLeft

theorem decides (x : PrimitiveGraph A) (y : PrimitiveGraph B) (p : Lag A B U V k) :
    primitive A B U x y p = true ↔ Realizes A B U := by
  unfold primitive
  have h := Nat.find_spec (valid_ticket x y p)
  generalize ticket (Nat.find (valid_ticket x y p)) = v at *
  cases v with
  | inl z => exact iff_of_true rfl (offers_iff.mp ⟨z,h⟩)
  | inr z => exact iff_of_false (by simp) (blocks_bad (z:=z) h)

end WilliamsSSE.Paper.Recognize
