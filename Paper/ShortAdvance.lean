import Paper.ShortFactor

/-!
# The edge lifting property survives the collapse
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ShortEdges
open Williams Williams.Components WilliamsSSE.Bridge WilliamsSSE.Signed WilliamsSSE.Paper
open Matrix Polynomial Periods Decoration
open scoped Fin.CommRing Fin.NatCast
variable {m n l d : ℕ} {A : Mat m m} {B : Mat n n} {g : Fin m → Fin n}
variable {t : ℕ} {C : Mat l l} {r : Fin l → ℕ}
variable (a : Cover A C r t) (v : Layer a.loc r t n)

namespace Cover

theorem final_rows (o : Ordered C r) :
    Rows v.p Always (a.compressed v) (C.submatrix id v.p) (a.number v) where
  land x j u _ h := by
    obtain ⟨i,b,_,rfl,k,rfl⟩ := (a.factor v o).reach x j u h
    rw [a.decode,v.through]
    exact (a.incoming v o).land i j b trivial k
  once x y j u b _ _ hu hb e z := by
    obtain ⟨i,w,_,rfl,p,rfl⟩ := (a.factor v o).reach x j u hu
    obtain ⟨k,h,_,rfl,q,rfl⟩ := (a.factor v o).reach y j b hb
    rw [v.through,v.through] at e
    rw [a.decode,a.decode] at z
    obtain ⟨rfl,rfl⟩ := (a.incoming v o).once i k j w h trivial trivial p q e z
    exact ⟨rfl,rfl⟩
  reach x j u hu := by
    obtain ⟨i,b,_,e,k,p⟩ := (a.incoming v o).reach x j u hu
    exact ⟨v.g i,_,trivial,(v.through i).trans e,(a.factor v o).land i j b trivial k,
      (a.decode v i j b).trans p⟩

def advance (o : Ordered C r) : Cover (a.compressed v) C r (t+1) where
  loc := v.p
  key := a.number v
  numbered := a.final_rows v o
  first := v.first
  eq i j k := (a.small v i j k).1
  unchanged i j u k := (a.small v i j k).2 u

end Cover

end WilliamsSSE.Paper.ShortEdges
end
