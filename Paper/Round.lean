import Paper.Commitment
import Mathlib.Data.Fintype.Sum

/-!
# One exchange

Only the raw challenge determines the two views. The sum check precedes
that challenge. The soundness result permits different opening seeds on
overlapping views and a malicious first message.
-/
set_option autoImplicit false
namespace SSEID.Protocol
open Codec Game Binding

abbrev Trio (A : Type) := A × A × A

inductive Position
  | first
  | second
  | third
  deriving DecidableEq

def position (e : Fin 4) : Position :=
  if e = 1 then .second else if e = 2 then .third else .first

def turn {A : Type} : Trio A ≃ Trio A where
  toFun x := (x.2.1,x.2.2,x.1)
  invFun x := (x.2.2,x.1,x.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

def rotate {A : Type} (i : Position) : Trio A ≃ Trio A :=
  match i with
  | .first => Equiv.refl _
  | .second => turn
  | .third => turn.symm

def select {A : Type} (i : Position) (x : Trio A) : A × A :=
  ((rotate i x).1,(rotate i x).2.1)

abbrev Opening (p : Params) := View p × Seed p
abbrev Reply (p : Params) := Opening p × Opening p
abbrev Message (p : Params) := Trio (Pad p) × Trio (Mask p)
abbrev Frame (p : Params) := Message p × Reply p
abbrev CoreCoins (p : Params) := (Share p × Share p) × Trio (Mask p)
abbrev Coins (p : Params) := CoreCoins p × Trio (Seed p)

instance gateFintype {d b h : ℕ} : Fintype (Gate d b h) :=
  Fintype.ofEquiv _ (gateParts d b h).symm

noncomputable section
open scoped Classical

variable (p : Params) (P : Public p) (G : Generator p) (D : VerifierString p)

def openings (x : Share p) (c : Coins p) : Trio (Opening p) :=
  (((c.1.1.1,c.1.2.1),c.2.1),
    ((c.1.1.2,c.1.2.2.1),c.2.2.1),
    ((x-c.1.1.1-c.1.1.2,c.1.2.2.2),c.2.2.2))

def commitOpen (a : Opening p) : Pad p := commitment p G D a.1 a.2

def localY (b : Mask p) (v w : View p) : Mask p :=
  ans (F p P) b v.1 w.1 v.2 w.2

def constants : Trio (Mask p) := (F p P 0,0,0)

def message (a : Trio (Opening p)) : Message p :=
  ((commitOpen p G D a.1,commitOpen p G D a.2.1,commitOpen p G D a.2.2),
   (localY p P (F p P 0) a.1.1 a.2.1.1,
    localY p P 0 a.2.1.1 a.2.2.1,
    localY p P 0 a.2.2.1 a.1.1))

def joined (a : Trio (Opening p)) : Share p := a.1.1.1 + a.2.1.1.1 + a.2.2.1.1

def sumOk (m : Message p) : Prop := m.2.1 + m.2.2.1 + m.2.2.2 = 0

def checks (m : Message p) (i : Position) (a : Reply p) : Prop :=
  sumOk p m ∧
  commitOpen p G D a.1 = (rotate i m.1).1 ∧
  commitOpen p G D a.2 = (rotate i m.1).2.1 ∧
  (rotate i m.2).1 = localY p P (rotate i (constants p P)).1 a.1.1 a.2.1

def honest (x : Share p) (i : Position) (c : Coins p) : Frame p :=
  let a := openings p x c
  (message p P G D a, select i a)

theorem message_sum (a : Trio (Opening p)) :
    let m := message p P G D a
    m.2.1 + m.2.2.1 + m.2.2.2 = F p P (joined p a) :=
  three_add (quadratic p P) _ _ _ _ _ _

theorem joined_openings (x : Share p) (c : Coins p) :
    joined p (openings p x c) = x := by
  unfold joined openings
  dsimp
  abel

theorem completeness (x : Share p) (hx : F p P x = 0) (c : Coins p) (i : Position) :
    let f := honest p P G D x i c
    checks p P G D f.1 i f.2 := by
  have hs : sumOk p (message p P G D (openings p x c)) :=
    (message_sum p P G D _).trans ((congrArg (F p P) (joined_openings p x c)).trans hx)
  cases i <;> exact ⟨hs,rfl,rfl,rfl⟩

theorem completeness_word (z : Factors p.d p.h) (hz : statement p P z)
    (c : Coins p) (e : Fin 4) :
    let f := honest p P G D (encode p z hz.2.1) (position e) c
    checks p P G D f.1 (position e) f.2 :=
  completeness p P G D _ (encode_zero hz) c _

/-- Use only the first view of each of the three selected responses. -/
def recover (a b c : Reply p) : Factors p.d p.h :=
  readFactors (a.1.1.1 + b.1.1.1 + c.1.1.1)

theorem three_checks (hp : format p P) (hD : ¬Bad p.viewBits G D)
    (m : Message p) (a b c : Reply p)
    (ha : checks p P G D m .first a)
    (hb : checks p P G D m .second b)
    (hc : checks p P G D m .third c) :
    statement p P (recover p a b c) := by
  have hab : a.2.1 = b.1.1 := view_unique p G D hD
    (s:=a.2.2) (s':=b.1.2) (ha.2.2.1.trans hb.2.1.symm)
  have hbc : b.2.1 = c.1.1 := view_unique p G D hD
    (s:=b.2.2) (s':=c.1.2) (hb.2.2.1.trans hc.2.1.symm)
  have hca : c.2.1 = a.1.1 := view_unique p G D hD
    (s:=c.2.2) (s':=a.1.2) (hc.2.2.1.trans ha.2.1.symm)
  have hy0 : m.2.1 = localY p P (F p P 0) a.1.1 a.2.1 := ha.2.2.2
  have hy1 : m.2.2.1 = localY p P 0 b.1.1 b.2.1 := hb.2.2.2
  have hy2 : m.2.2.2 = localY p P 0 c.1.1 c.2.1 := hc.2.2.2
  have hs := ha.1
  unfold sumOk at hs
  rw [hy0,hy1,hy2,hab,hbc,hca] at hs
  unfold localY at hs
  rw [three_add (quadratic p P)] at hs
  exact ⟨hp,((zeros p P hp _).mp hs).2⟩

end
end SSEID.Protocol
