import Paper.BilateralTandem
import Paper.BilateralReverse

/-!
# Reducing both directions to one-block codes
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy
open scoped Classical
variable {G H K : Graph} {m n a b : ℕ}

theorem drop_inverse {C : Code G H} (h : C.Reads 0 0) (p : C.inv.Reads m n) :
    ∃ (J K : Graph) (D : Code J K), Williams.Subdivision.SSE G.M J.M ∧
      Williams.Subdivision.SSE H.M K.M ∧ D.Reads 0 0 ∧ D.inv.Reads m 0 := by
  induction n generalizing G H with
  | zero => exact ⟨G,H,C,.same _,.same _,h,p⟩
  | succ n ih =>
    obtain ⟨f,hf⟩ := h.ask
    obtain ⟨J,K,D,r,s,u,v⟩ := ih (tandem_forward C f hf) (tandem_backward C f hf p)
    exact ⟨J,K,D,(split_step G f).join r,(split_step H id).join s,u,v⟩

def LocalPair (G H : Graph) : Prop :=
  ∃ C : Code G H, C.Reads 0 0 ∧ C.inv.Reads 0 0

theorem reduce (e : BlockEquivalent G H) :
    ∃ J K : Graph, Williams.Subdivision.SSE G.M J.M ∧
      Williams.Subdivision.SSE H.M K.M ∧ LocalPair J K := by
  obtain ⟨C,⟨m,n,h⟩,p⟩ := e
  obtain ⟨J,D,r,s,a,b,t⟩ := drop_forward h p
  have v : D.flip.inv.Reads b a := t.flip
  obtain ⟨K,E,u,w,i,j,q⟩ := drop_forward s.flip ⟨_,_,v⟩
  obtain ⟨P,Q,F,y,z,d,f⟩ := drop_inverse w q
  have g : F.flip.inv.Reads 0 i := f.flip
  obtain ⟨L,M,T,k,l,c,o⟩ := drop_inverse d.flip g
  exact ⟨L,M,r.join ((u.join y).dual.join k),z.dual.join l,⟨T,c,o⟩⟩

end WilliamsSSE.Paper.Conjugacy
end
