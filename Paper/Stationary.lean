import Paper.Periods
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Ordered stationary automorphisms

A representative consists of U at delay a with a lag certificate.
Two matrices represent the same action exactly when raising both to
a common level gives literal equality. Delays are retained, so the
shift itself has not been divided out of the automorphism group.
-/

set_option autoImplicit false

namespace WilliamsSSE.Paper.Stationary
open Williams Williams.Components Signed Matrix

variable {m n r k j : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat r r}

theorem join_lag {U : Mat m n} {V : Mat n m} {P : Mat n r} {Q : Mat r n}
    (x : Lag A B U V k) (y : Lag B C P Q j) :
    Lag A C (U*P) (Q*V) (k+j) := by
  constructor
  · rw [← Matrix.mul_assoc,x.left,Matrix.mul_assoc,y.left,Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc,y.right,Matrix.mul_assoc,x.right,Matrix.mul_assoc]
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc P,y.first,← Matrix.mul_assoc,
      ← Components.commute x.left,Matrix.mul_assoc,x.first,← pow_add,Nat.add_comm]
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc V,x.last,← Matrix.mul_assoc,
      ← Components.commute y.right,Matrix.mul_assoc,y.last,← pow_add]

theorem shift_product {U : Mat m n} (h : A*U=U*B) (P : Mat n r) (a b : ℕ) :
    A^(a+b) * (U*P) = A^a * U * (B^b * P) := by
  rw [pow_add,Matrix.mul_assoc,← Matrix.mul_assoc (A^b),Components.commute h,
    Matrix.mul_assoc,Matrix.mul_assoc]

structure Rep (A : Mat m m) (B : Mat n n) where
  U : Mat m n
  V : Mat n m
  k : ℕ
  a : ℕ
  lag : Lag A B U V k

namespace Rep

def comp (x : Rep A B) (y : Rep B C) : Rep A C where
  U := x.U * y.U
  V := y.V * x.V
  k := x.k + y.k
  a := x.a + y.a
  lag := join_lag x.lag y.lag

def idRep (A : Mat m m) : Rep A A :=
  ⟨1,1,0,0,by constructor <;> simp⟩

def rev (x : Rep A B) : Rep B A :=
  ⟨B^x.a * x.V,x.U,x.a+x.k,x.k,SG.reverse_lag (x.lag.delay x.a)⟩

def Same (x y : Rep A B) : Prop :=
  ∃ b c : ℕ, b + x.a = c + y.a ∧ A^b * x.U = A^c * y.U

theorem refl (x : Rep A B) : Same x x := ⟨0,0,rfl,rfl⟩

theorem symm {x y : Rep A B} (h : Same x y) : Same y x := by
  obtain ⟨a,b,e,h⟩ := h
  exact ⟨b,a,e.symm,h.symm⟩

theorem trans {x y z : Rep A B} (h : Same x y) (g : Same y z) : Same x z := by
  obtain ⟨a,b,h,h'⟩ := h
  obtain ⟨c,d,g,g'⟩ := g
  refine ⟨c+a,b+d,by omega,?_⟩
  rw [pow_add,Matrix.mul_assoc,h',← Matrix.mul_assoc,← pow_add,Nat.add_comm c b,
    pow_add,Matrix.mul_assoc,g',← Matrix.mul_assoc,← pow_add]

theorem congr {x x' : Rep A B} {y y' : Rep B C} (h : Same x x') (g : Same y y') :
    Same (x.comp y) (x'.comp y') := by
  obtain ⟨a,b,h,h'⟩ := h
  obtain ⟨c,d,g,g'⟩ := g
  refine ⟨a+c,b+d,by dsimp [comp]; omega,?_⟩
  dsimp only [comp]
  rw [shift_product x.lag.left,shift_product x'.lag.left,h',g']

theorem rev_comp (x : Rep A B) : Same (x.rev.comp x) (idRep B) := by
  refine ⟨0,x.a+x.k,by simp [rev,comp,idRep,Nat.add_comm],?_⟩
  simp only [rev,comp,idRep,pow_zero,Matrix.one_mul,Matrix.mul_one]
  rw [Matrix.mul_assoc,x.lag.last,pow_add]

theorem comp_rev (x : Rep A B) : Same (x.comp x.rev) (idRep A) := by
  refine ⟨0,x.a+x.k,by simp [rev,comp,idRep],?_⟩
  simp only [rev,comp,idRep,pow_zero,Matrix.one_mul,Matrix.mul_one]
  rw [← Matrix.mul_assoc,← Components.commute x.lag.left,Matrix.mul_assoc,x.lag.first,pow_add]

instance : Setoid (Rep A B) := ⟨Same,refl,symm,trans⟩

theorem raise_realizes {U : Mat m n} (a : ℕ) : Realizes A B (A^a*U) ↔ Realizes A B U := by
  refine ⟨?_,fun h => LagSearch.forward h _⟩
  rintro ⟨i,w⟩
  exact ⟨i+a,by rwa [pow_add,Matrix.mul_assoc]⟩

theorem realizes_congr {x y : Rep A B} (h : Same x y) :
    Realizes A B x.U ↔ Realizes A B y.U := by
  obtain ⟨a,b,_,he⟩ := h
  rw [← raise_realizes a,he,raise_realizes]

end Rep

def Actions (A : Mat m m) (B : Mat n n) := Quotient (inferInstance : Setoid (Rep A B))

def action (x : Rep A B) : Actions A B := Quotient.mk _ x

theorem action_eq {x y : Rep A B} : action x = action y ↔ x.Same y :=
  Quotient.eq

theorem cases_action (x : Actions A B) : ∃ w : Rep A B, x = action w :=
  ⟨Quotient.out x,(Quotient.out_eq x).symm⟩

def realized : Actions A B → Prop :=
  Quotient.lift (fun x : Rep A B => Realizes A B x.U)
    (fun _ _ h => propext (Rep.realizes_congr h))

def compose : Actions A B → Actions B C → Actions A C :=
  Quotient.map₂ Rep.comp (fun _ _ h _ _ g => Rep.congr h g)

noncomputable def reverse (x : Actions A B) : Actions B A := action (Quotient.out x).rev

theorem compose_assoc {s : ℕ} {D : Mat s s} (x : Actions A B) (y : Actions B C)
    (z : Actions C D) : compose (compose x y) z = compose x (compose y z) := by
  obtain ⟨u,rfl⟩ := cases_action x
  obtain ⟨v,rfl⟩ := cases_action y
  obtain ⟨w,rfl⟩ := cases_action z
  apply action_eq.mpr
  exact ⟨0,0,by simp [Rep.comp,Nat.add_assoc],by simp [Rep.comp,Matrix.mul_assoc]⟩

theorem compose_id (x : Actions A B) : compose x (action (Rep.idRep B)) = x := by
  obtain ⟨u,rfl⟩ := cases_action x
  apply action_eq.mpr
  exact ⟨0,0,by simp [Rep.comp,Rep.idRep],by simp [Rep.comp,Rep.idRep]⟩

theorem id_compose (x : Actions A B) : compose (action (Rep.idRep A)) x = x := by
  obtain ⟨u,rfl⟩ := cases_action x
  apply action_eq.mpr
  exact ⟨0,0,by simp [Rep.comp,Rep.idRep],by simp [Rep.comp,Rep.idRep]⟩

theorem reverse_compose (x : Actions A B) :
    compose (reverse x) x = action (Rep.idRep B) := by
  have he : action (Quotient.out x) = x := Quotient.out_eq x
  unfold reverse
  conv_lhs => rhs; rw [← he]
  exact action_eq.mpr (Rep.rev_comp _)

theorem compose_reverse (x : Actions A B) :
    compose x (reverse x) = action (Rep.idRep A) := by
  have he : action (Quotient.out x) = x := Quotient.out_eq x
  unfold reverse
  conv_lhs => lhs; rw [← he]
  exact action_eq.mpr (Rep.comp_rev _)

noncomputable instance actionGroup : Group (Actions A A) where
  mul := compose
  one := action (Rep.idRep A)
  inv := reverse
  mul_assoc := compose_assoc
  mul_one := compose_id
  one_mul := id_compose
  inv_mul_cancel := reverse_compose

end WilliamsSSE.Paper.Stationary
