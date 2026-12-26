import Paper.ThirdInputs

/-! # Reusing the strict and inclusive tails -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LowPeriods.Arithmetic
open Williams.PositiveDelay Williams.StationaryTriangles WilliamsSSE.Signed
open Matrix Finset
open scoped Fin.CommRing Fin.NatCast
variable {m n : ℕ}

theorem from_table (i j : Fin m) (k : Fin n) :
    Term (ready m n) 0 (fun x => fromHere (face x.1 x.2 i j) k) := by
  apply wire
  apply Or.inr
  exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨j,k.val,Nat.zero_le _,k.isLt.le,rfl⟩⟩

theorem after_table (i j : Fin m) (k : Fin n) :
    Term (ready m n) 0 (fun x => above (face x.1 x.2 i j) k) := by
  apply wire
  apply Or.inr
  exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨j,k.val+1,Nat.zero_le _,k.isLt,rfl⟩⟩

theorem mass_cost (i : Fin m) (k : Fin n) :
    Term (ready m n) 1 (fun x => mass x.1 x.2 i k) := face_cost (input_mem m n) i i k

theorem col_cost (i : Fin m) (k : Fin n) :
    Term (ready m n) (m*(2+1)) (fun x => colTail x.1 x.2 i k) :=
  sum (constants m n) (fun u => ((constants m n).get (yes (i < u))).mul (mass_cost u k))

theorem first_cost (i j u : Fin m) (k : Fin n) :
    Term (ready m n) 8 (fun x => firstPart x.1 x.2 i j u k) := by
  have f := face_cost (input_mem m n)
  have p := ((from_table i j k).mul (after_table j u k)).mul (f u i k)
  have q := ((after_table i j k).mul (f j u k)).mul (from_table u i k)
  exact ((constants m n).get (yes (Leads i j u))).mul (p.sub q)

end WilliamsSSE.Paper.LowPeriods.Arithmetic
end
