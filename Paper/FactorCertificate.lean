import Paper.FactorLinks

/-!
# Exact binary relation and primitive recursive certificate checking
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit.Encoding
open Binding Codec Protocol Game
open WilliamsSSE (Square ValidWord rectangle decode)
open WilliamsSSE.Checks (flatten rectangle_flatten)
open scoped Classical
variable {d h b : ℕ} {A B : Mat d} {z : Factors d h}

def matrixCode (A : Mat d) : WilliamsSSE.Code := (d,flatten (Matrix.of A))

theorem decode_code (A : Mat d) : WilliamsSSE.decode (matrixCode A) = vertex A :=
  congrArg (fun U => (⟨d,U⟩ : Square)) (rectangle_flatten (Matrix.of A))

def endpointsCode (p : Params) (y : Vec p.endpointBits) : WilliamsSSE.Checks.Input :=
  let u := Endpoint.unpack p ((endpoints p).symm y)
  (matrixCode u.1,matrixCode u.2)

def certificate (p : Params) (w : Vec p.n) : WilliamsSSE.Word :=
  factorList (decodeWord p w)

theorem certificate_length (p : Params) (w : Vec p.n) :
    (certificate p w).length = 2*p.lam :=
  (factor_length _).trans (Params.h_succ p)

theorem checked_bits (p : Params) (y : Vec p.endpointBits) (w : Vec p.n) :
    validBits p y w ↔
      WilliamsSSE.Checks.accepts (endpointsCode p y) (certificate p w) = true := by
  rw [WilliamsSSE.Checks.accepts_iff]
  let u := Endpoint.unpack p ((endpoints p).symm y)
  change (format p u ∧ Chain p.b u.1 u.2 (decodeWord p w)) ↔
    ValidWord (WilliamsSSE.decode (matrixCode u.1)) (WilliamsSSE.decode (matrixCode u.2)) (factorList (decodeWord p w))
  rw [decode_code,decode_code,chain_iff]
  exact ⟨fun h => h.2.2, fun e => ⟨unpack_fmt _ _,valid _ _,e⟩⟩

theorem certificate_products (p : Params) (y : Vec p.endpointBits) (w : Vec p.n) :
    validBits p y w ↔
      ∃! z, WilliamsSSE.Paper.Words.Reads (WilliamsSSE.decode (endpointsCode p y).1)
        (WilliamsSSE.decode (endpointsCode p y).2) (certificate p w) z :=
  (checked_bits p y w).trans (WilliamsSSE.Paper.Words.checked_products _ _)

end SSEID.Circuit.Encoding
end
