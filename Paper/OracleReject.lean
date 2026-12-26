import Paper.OracleAccept
import Paper.OracleTrace

/-! # A decidable check for a rejection certificate -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Recognize
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open Signed LocalTest Tables Matrix Finset
variable {m n r k d b : ℕ} {A : Mat m m} {B : Mat n n}
  {U : Mat m n} {V : Mat n m}


abbrev Warning := (ℕ × ℕ × ℕ) × Walk

def blocks (A : Mat m m) (B : Mat n n) (U : Mat m n) (v : Warning) :=
  let e := book v.1.1
  Accept e ∧ Periods.small e.2.1 A ∧ (v.1.2.2 : Tables.Ring e) ≠ 0 ∧
    path (verdict e).rule A B (A^v.1.2.1 * U) v.1.2.2 v.2

instance blocks_dec (A : Mat m m) (B : Mat n n) (U : Mat m n) (v : Warning) :
    Decidable (blocks A B U v) := by
  unfold blocks
  infer_instance

theorem blocks_iff :
    (∃ z, blocks A B U z) ↔ universal.Objection A B U := by
  rw [Scheme.witness_iff]
  constructor
  · rintro ⟨⟨⟨t,d,v⟩,w⟩,h,u,y,q⟩
    have g := (signed_iff (verdict (book t)).rule A B (A^d * U) v).mp ⟨w,q⟩
    rw [verdict_eq] at g
    exact ⟨(t,d,v),(inspect_domain _ _).mpr ⟨h,u⟩,y,g⟩
  · rintro ⟨⟨t,d,v⟩,h,y,q⟩
    have g : Chain (verdict (book t)).rule (ints A) (ints B) (ints (A^d * U)) v := by
      rw [verdict_eq]
      exact q
    obtain ⟨a,u⟩ := (inspect_domain (book t) A).mp h
    obtain ⟨w,z⟩ := (signed_iff _ _ _ _ _).mpr g
    exact ⟨((t,d,v),w),a,u,y,z⟩

theorem blocks_bad {z} (p : blocks A B U z) : ¬ Realizes A B U :=
  Scheme.sound (blocks_iff.mp ⟨z,p⟩)

theorem bad_blocks (h : Corners.PrimitiveBad A B U) : ∃ z, blocks A B U z :=
  blocks_iff.mpr (SG.complete (SG.reduction Timing.primitive_realization) h)

end WilliamsSSE.Paper.Recognize
