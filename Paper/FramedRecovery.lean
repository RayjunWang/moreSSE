import Paper.FramedLength

/-!
# Every accepted stream corresponds to a unique accepted transcript
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Protocol.Wire.Framed
open Binding Codec Game
open scoped Classical
variable (p : Params) (P : Public p) (G : Generator p)

theorem packet_image (D : VerifierString p) (s e a : Bits)
    (h : packet p P G D s e a) :
    ∃ q : Packet p, (write (first p) q.1,write challenge q.2.1,write (reply p) q.2.2) =
      (s,e,a) := by
  obtain ⟨m,k,i,j,u,t,_⟩ := h
  exact ⟨(m,i,u),Prod.ext ((screened _ _ _).mp k).1.symm
    (Prod.ext ((parsed _ _ _).mp j).symm ((parsed _ _ _).mp t).symm)⟩

theorem review_image (s : Stream p) :
    review p P G s ↔ ∃! v, frames p ((transcript p).symm v) = s ∧ verifies p P G v := by
  constructor
  · intro h
    obtain ⟨D,u,r⟩ := h.2
    choose q w using fun i => packet_image p P G D _ _ _ (r i)
    have e : frames p (D,q) = s := Prod.ext ((parsed _ _ _).mp u).symm (funext w)
    have a : frames p ((transcript p).symm (transcript p (D,q))) = s := by
      rwa [Equiv.symm_apply_apply]
    refine ⟨transcript p (D,q),⟨a,(review_iff _ _ _ _).mp (a.symm ▸ h)⟩,?_⟩
    exact fun _ k => (transcript p).symm.injective (frames_injective p (k.1.trans a.symm))
  rintro ⟨v,⟨rfl,h⟩,_⟩
  exact (review_iff _ _ _ _).mpr h

theorem accepted_size (s : Stream p) (h : review p P G s) : size p s = p.sessionBits := by
  obtain ⟨v,⟨rfl,_⟩,_⟩ := (review_image _ _ _ _).mp h
  exact length_exact p _

end SSEID.Protocol.Wire.Framed
end
