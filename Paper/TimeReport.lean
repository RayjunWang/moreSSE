import Paper.TimePacketRead

/-! # A presentation of the quotient and the computed cyclic representative -/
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
open WilliamsSSE.Periods

structure Report (N : ℕ) where
  counts : Fin N → ℕ
  value : SG.Vector N

def Report.code {N : ℕ} (r : Report N) :=
  Nat.pair (encode r.counts 0) (encode (fun i => (r.value i).val) 0)

theorem Report.injective {N : ℕ} : Function.Injective (Report.code (N:=N)) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  obtain ⟨q,w⟩ := unpair_eq h
  have t : a=c := fields_equal q
  have u : b=d := funext fun i => Fin.ext (congrFun (fields_equal w) i)
  subst c d
  rfl

def Report.relations {N : ℕ} (z : Report N) : AddSubgroup (SG.Vector N) :=
  AddSubgroup.closure {v | ∃ i : Fin N,
    (0<z.counts i ∧ ∃ j, SG.rotation N (i.val+1) j=v) ∨
    (i.val+1<z.counts i ∧ SG.sign N (i.val+1)=v)}

def Packet.report (z : Packet) : Report z.level :=
  ⟨fun i => count (i.val+1) z.A.2,z.price⟩

theorem Packet.relations (z : Packet) :
    z.report.relations = SG.group z.A.2 z.level := rfl

theorem Packet.class_correct (z : Packet) (p : z.valid) :
    (QuotientAddGroup.mk z.report.value : SG.Vector z.level ⧸ z.report.relations) =
      QuotientAddGroup.mk (fees z.level z.word) := by
  rw [← sub_eq_zero,← QuotientAddGroup.mk_sub,QuotientAddGroup.eq_zero_iff]
  exact price_mod p z.level

theorem Packet.report_read : Can packets fun z => z.report.code := by
  obtain ⟨p,_,a,_,d,_⟩ := Packet.access
  apply Can.pair
  · apply d.encode (.lit 0)
    intro Y Δ v i t
    exact (p.pull v).census (a.pull v) (t.brief (d.pull v))
  · apply d.encode (.lit 0)
    intro Y Δ v i t
    exact Packet.price_known v t

theorem report_time : Polytime Packet.size Packet.code fun z => z.report.code :=
  Packet.report_read.compute.rebase Packet.cost

theorem zero_time : Polytime (fun z : {z : Packet // z.valid} => z.val.size)
    (fun z => z.val.code) (fun z => bit z.val.vanishes) := by
  obtain ⟨p,_,a,_,d,_⟩ := Packet.access
  let v := Query.incl packets Packet.valid
  have b : Test (packets.sub Packet.valid) (fun z => z.val.vanishes) :=
    ((Packet.price_known.member p a d).pull v).congr fun z => z.val.correct z.property
  exact b.compute.rebase (Packet.cost.after Subtype.val)

end Route

end WilliamsSSE.Paper.Fast
end
