import Paper.KeyPacket

/-!
# Binary public keys, fixed-width words and the complete exchange
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit.Encoding
open Rates Binding Codec Protocol Game
open scoped Classical

def publicOf (p : Params) (a : Vec p.endpointBits) : Public p :=
  Endpoint.unpack p ((endpoints p).symm a)

abbrev Draw (p : Params) :=
  VerifierString p × (Fin p.rounds → Coins p) × (Fin p.rounds → Fin 4)

def drawBits (p : ℕ → Params) : Ports (fun n => Draw (p n)) :=
  Circuit.pair (vs p)
    (Circuit.pair (tape (Rounds p) (coins p)) (tape (Rounds p) label))

def channel (p : Params) (G : Generator p) (a : Vec p.endpointBits)
    (z : Vec p.n) (r : Draw p) : Vec p.sessionBits :=
  Protocol.Wire.exchange p (publicOf p a) G r.1
    (encode p (decodeWord p z) (valid p z)) r.2.1 r.2.2

def accepts (p : Params) (G : Generator p) (a : Vec p.endpointBits)
    (t : Vec p.sessionBits) :=
  Protocol.Wire.verifies p (publicOf p a) G t

theorem completeness (p : Params) (G : Generator p) (a : Vec p.endpointBits)
    (z : Vec p.n) (h : validBits p a z) (r : Draw p) :
    accepts p G a (channel p G a z r) :=
  Protocol.Wire.verifies_exchange p (publicOf p a) G r.1 (decodeWord p z) h r.2.1 r.2.2

theorem enrollment_complete (p : Params) (G : Generator p) (x : Vec p.m)
    (r : Draw p) :
    accepts p G (publicBits p x)
      (channel p G (publicBits p x) (privateBits p x) r) :=
  completeness p G _ _ (correct p x) r

def randomWidth (p : Params) :=
  (p.k+p.viewBits-1) + (p.rounds*p.proverCoins + p.rounds*2)

def randomBits (p : Params) : Draw p ≃ Vec (randomWidth p) :=
  join (Equiv.refl (VerifierString p))
    (join (fields p.rounds (Protocol.Wire.coins p)) (fields p.rounds Protocol.Wire.challenge))

theorem uniform_draw (p : Params) (T : Draw p → ℚ) :
    avg (fun u => T ((randomBits p).symm u)) = avg T :=
  avg_equiv (randomBits p).symm _ _ (fun _ => rfl)

end SSEID.Circuit.Encoding
end
