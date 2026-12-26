import Paper.TimeRecord

/-! # Polynomial-time parsing of paired fields and oriented letters -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Williams.PositiveDelay Matrix Finset
open Machine.Binary
open ShortLag (digits)

theorem Can.fst (p : Can Γ fun x => Nat.pair (a x) (b x)) :
    Can Γ a := p.left.congr fun _ => congrArg Prod.fst (Nat.unpair_pair ..)

theorem Can.snd (p : Can Γ fun x => Nat.pair (a x) (b x)) :
    Can Γ b := p.right.congr fun _ => congrArg Prod.snd (Nat.unpair_pair ..)

theorem Can.unary (p : Can Γ fun x => 2^(n x)) : Brief Γ n :=
  (p.sizeBrief.sub (.lit 1)).congr fun _ => by rw [Nat.size_pow,Nat.add_sub_cancel]

namespace Route
variable {w : X → Letter} {h : ∀ x, 0<n x}

theorem Letter.readCost (p : Can Γ fun x => (w x).code) (d : Brief Γ n)
    (h : ∀ x, 0<n x) : Colors Γ (fun x => (w x).pivotCost (h x)) := by
  unfold Letter.code at p
  have a := p.fst.fst.unary
  have b := p.fst.snd.unary
  have r := Entries.decode (A:=fun x => (w x).R) a b p.snd.fst
  have s := Entries.decode (A:=fun x => (w x).S) b a p.snd.snd.fst
  have z : Test Γ (fun x => (w x).back=true) := (p.snd.snd.snd.eq (.lit 1)).congr
    fun x => by cases (w x).back <;> simp
  have t := r.total s a b d h
  exact Colors.ite z t.neg t

structure Packet where
  A : WilliamsSSE.Square
  B : WilliamsSSE.Square
  level : ℕ
  len : ℕ
  item : Fin len → Letter

def Packet.code (z : Packet) :=
  Nat.pair (write z.A (write z.B 1))
    (Nat.pair (Nat.pair (2^z.level) (2^z.len)) (encode (fun i => (z.item i).code) 0))

def Packet.size (z : Packet) :=
  ShortLag.size z.A + ShortLag.size z.B + z.level + z.len + (∑ i, (z.item i).size) + 1

def Packet.word (z : Packet) := List.ofFn z.item
def Packet.valid (z : Packet) := Runs (ints z.A.2) (ints z.B.2) z.word
def Packet.price (z : Packet) := Route.price z.level z.A.2 z.B.2 z.word
def Packet.vanishes (z : Packet) := fees z.level z.word ∈ SG.group z.A.2 z.level

theorem Packet.correct (z : Packet) (p : z.valid) :
    z.price ∈ SG.group z.A.2 z.level ↔ z.vanishes := price_zero p _

end Route

end WilliamsSSE.Paper.Fast
end
