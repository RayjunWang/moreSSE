import Paper.TimePacket

/-! # Polynomial-time reading of the endpoints, truncation and oriented letters -/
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
namespace Route
variable {w : X → Letter} {h : ∀ x, 0<n x}

def packets := binary Packet.code

theorem Packet.access :
    Entries packets (fun x => ints x.A.2) ∧ Entries packets (fun x => ints x.B.2) ∧
    Brief packets (fun x => x.A.1) ∧ Brief packets (fun x => x.B.1) ∧
    Brief packets Packet.level ∧ Brief packets Packet.len ∧
    Can packets (fun x => encode (fun i => (x.item i).code) 0) := by
  have p : Can packets Packet.code := .tag
  unfold Packet.code at p
  have e (x : Packet) := write_pos x.B (show 0 < 1 by decide)
  have u := p.fst.skipSquare e
  have d := p.snd.fst
  exact ⟨p.fst.square e,u.square (fun _ => Nat.zero_lt_one),p.fst.order e,
    u.order (fun _ => Nat.zero_lt_one),d.fst.unary,d.snd.unary,p.snd.snd⟩

theorem Packet.price_known : Colors packets Packet.price := by
  obtain ⟨p,q,a,b,d,l,t⟩ := Packet.access
  apply Colors.branch ((Can.lit 0).lt d.can)
  · let v := Query.incl packets fun x => 0<x.level
    have e : ∀ y, 0 < (v y).level := fun y => y.property
    have k := d.pull v
    have r := (p.pull v).endpoint (a.pull v) k e
    have s := (q.pull v).endpoint (b.pull v) k e
    have u : Colors (packets.sub fun x => 0<x.level) fun y =>
        ∑ i, Letter.pivotCost (e y) ((v y).item i) := by
      apply Colors.sumFin (l.pull v)
      intro Y Δ f i g
      let o := v.comp f
      exact Letter.readCost ((t.pull o).field (l.pull o) g) (d.pull o) (fun y => e (f y))
    refine ((r.sub s).add u).congr fun y => ?_
    simp only [Packet.price,Route.price,dif_pos y.property,raw,word,List.map_ofFn,
      List.sum_ofFn,v,Query.incl,Function.comp_def]
    rfl
  · exact Colors.zero.congr fun y => by rw [Packet.price,Route.price,dif_neg y.property]

end Route

end WilliamsSSE.Paper.Fast
end
