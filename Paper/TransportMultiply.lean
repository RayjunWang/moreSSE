import Paper.TransportMap

/-! # Polynomial block identities and the action on the named generating columns -/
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

def present (X : Fin m ↪ Fin n) (A : Matrix (Fin m) (Fin m) ℤ) :=
  1 - spread X X ((Polynomial.X:Z) • cm A)

def names (X : Fin m ↪ Fin n) (a : Fin m → M) := Marks.cols a (inclusion (R:=Z) X)ᵀ

def lag (C : Matrix (Fin d) (Fin m) ℤ) := (Polynomial.X:Z) • cm C

theorem src (A : Matrix (Fin m) (Fin d) ℤ) (C : Matrix (Fin d) (Fin m) ℤ) :
    present X (A*C)=1-spread X Y (cm A)*spread Y X (lag C) := by
  rw [multiply,lag,Matrix.mul_smul,present,cm_mul]

theorem dst (A : Matrix (Fin m) (Fin d) ℤ) (C : Matrix (Fin d) (Fin m) ℤ) :
    present Y (C*A)=1-spread Y X (lag C)*spread X Y (cm A) := by
  rw [multiply,lag,Matrix.smul_mul,present,cm_mul]

theorem elementary_equation {S : Type} [Ring S] {F G : S} (u : F*F=0) :
    (1+G)*(1-F)*(1-F*G)=(1-G*F)*((1-F)*(1+G)) := by
  have a : (1-F)*(1-F*G)=1-F-F*G := by
    rw [mul_sub,mul_one,sub_mul,one_mul,← mul_assoc,u,zero_mul,sub_zero]
  have b : (1-G*F)*(1-F)=1-F-G*F := by
    rw [sub_mul,one_mul,mul_sub,mul_one,mul_assoc,u,mul_zero,sub_zero]
  rw [mul_assoc,a,← mul_assoc (1-G*F),b,add_mul,one_mul,mul_add,mul_one,
    mul_sub,mul_sub,mul_one,sub_mul,sub_mul,one_mul,mul_assoc G F G]
  abel

theorem names_act (a : Fin m → M) (A : Matrix (Fin m) (Fin d) Z) :
    Marks.cols (names X a) (spread X Y A)=names Y (Marks.cols a A) := by
  rw [names,spread,← cols_mul,← Matrix.mul_assoc,
    ← Matrix.mul_assoc (inclusion X)ᵀ,retract,Matrix.one_mul,cols_mul]
  rfl

theorem named_equation {F G : Matrix (Fin n) (Fin n) Z} (g : F*F=0)
    (f : Marks.cols a F=b) (s : Marks.cols b G=a) :
    Marks.cols b ((1+G)*(1-F))=a := by
  have t : Marks.cols b F=0 := by
    rw [← f,← cols_mul,g]
    funext i
    simp [Marks.cols,Marks.ev,Matrix.col]
  rw [cols_mul,cols_add,cols_id,s,Delay.cols_sub,cols_id]
  have w : Marks.cols (b+a) F=b := by
    funext i
    rw [← show Marks.cols b F i + Marks.cols a F i=b i by rw [t,f,Pi.zero_apply,zero_add]]
    simp [Marks.cols,Marks.ev,Pi.add_apply,smul_add,Finset.sum_add_distrib]
  rw [w,add_comm,add_sub_cancel_right]

end WilliamsSSE.Paper.Transport
end
