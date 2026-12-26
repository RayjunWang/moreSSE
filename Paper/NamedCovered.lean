import Paper.NamedHom

/-! # A subgroup test using only a bounded lag for the generators -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Named
open Williams Williams.PositiveDelay Williams.Components Stationary Matrix
open WilliamsSSE.Signed (Mat Chain)
variable {m n p k j q i N c d : ℕ} {A : Mat m m} {B : Mat n n} {D₁ : Mat p p}
  {U : Mat m n} {V : Mat n m} {P : Mat n p}
  {X : ZMat m n} {Y : ZMat n m} {Z : ZMat n p} {u v : SG.Vector N}
open WilliamsSSE.Linear
variable {R : Type} [PartialOrder R] [Fintype R] [DecidableEq R]
  {r : Fin m → R} {W H : ZMat m m}
variable (a : Frame A r q) (t : Height (ints A^q) c) (b : Bright (ints A^q))

def Includes (A : Mat m m) (N K : ℕ) (G : AddSubgroup (SG.Vector N)) :=
  timeValue A N ∈ G ∧ ∀ k ≤ K, ∀ U V, Lag A A U V k →
    ∃ v ∈ G, SG.WordCost N A A U v

theorem Includes.transfer {K : ℕ} {G : AddSubgroup (SG.Vector N)} (l : Includes A N K G)
    (e : cls A N u=cls A N v) (h : v ∈ G) : u ∈ G := by
  have p : u-v ∈ AddSubgroup.zmultiples (timeValue A N) := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change cls A N (u-v)=0
    rw [map_sub,e,sub_self]
  obtain ⟨k,g⟩ := p
  have t : u-v ∈ G := g ▸ G.zsmul_mem l.1 k
  simpa using G.add_mem t h

theorem covers {G : AddSubgroup (SG.Vector N)}
    (l : Includes A N (Linear.total m q c d) G) (x : endos A r q)
    (h : x ∈ Submonoid.closure (seed A r q d)) :
    ∃ v ∈ G, bill a t b N x = cls A N v := by
  induction h using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨_,k,U,V,u,w,f⟩ := orient a t b hx
    obtain ⟨v,g,p⟩ := l.2 k u U V w
    exact ⟨v,g,bill_eq a t b _ (word_seen f p)⟩
  | one => exact ⟨0,G.zero_mem,by rw [bill_one,map_zero]⟩
  | mul _ _ _ _ h g =>
    obtain ⟨u,r,w⟩ := h
    obtain ⟨v,t,j⟩ := g
    exact ⟨u+v,G.add_mem r t,by rw [bill_mul,w,j,map_add]⟩

end WilliamsSSE.Paper.Named
end
