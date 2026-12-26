import Paper.ThirdRead

/-! # Cost of the remaining term for one pair of indices -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LowPeriods.Arithmetic
open Williams.PositiveDelay Williams.StationaryTriangles WilliamsSSE.Signed
open Matrix Finset
open scoped Fin.CommRing Fin.NatCast
variable {m n : ℕ}

theorem row_cost (i : Fin m) (k : Fin n) :
    Term (ready m n) (9*m+12) (fun x => rowPart x.1 x.2 i k) := by
  have h := constants m n
  have r := mass_cost i k
  have c := col_cost i k
  have p := r.mul (c.mul c)
  have q := ((r.add (h.get 1)).choose h).mul c
  have s := p.add q
  simp only [rowPart,pow_two]
  convert s using 1
  ring

theorem rest_cost (i : Fin m) (k : Fin n) :
    Term (ready m n) (9*m+25) (fun x => restPart x.1 x.2 i k) := by
  have h := constants m n
  have q := ((mass_cost i k).choose h).mul (after_table i i k)
  have v := left (input_mem m n) i k
  have t := (right (input_mem m n) k i).mul (v.cube h)
  exact ((row_cost i k).add q).add t

end WilliamsSSE.Paper.LowPeriods.Arithmetic
end
