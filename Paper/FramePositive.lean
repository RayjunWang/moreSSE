import Paper.FrameGroup

/-! # Positive small factors for an exact signed graph product -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Frames
open Matrix WilliamsSSE.Paper.Pivot
variable {I : Type} {m n r t : ℕ}
variable {Y : Z m n} {K : Z n n} {δ : ℤ}
variable {R : Type} [CommRing R] {s : ℕ}
variable {X Y' D : Fin s → Z r r} {P Q : Mat r} {u v : (Mat r)ˣ} {a b : ℕ}
variable {k : ℕ}

def reverse {G : Type} [Group G] (l : List G) := l.reverse.map (·⁻¹)

theorem reverse_prod {G : Type} [Group G] (l : List G) : (reverse l).prod = l.prod⁻¹ := by
  induction l with
  | nil => simp [reverse]
  | cons v l ih =>
    rw [List.prod_cons,_root_.mul_inv_rev,← ih]
    simp [reverse]

theorem reverse_mem {G : Type} [Group G] (l : List G) (x : G) :
    x ∈ reverse l ↔ x⁻¹ ∈ l := by
  simp only [reverse,List.mem_map,List.mem_reverse]
  exact ⟨fun ⟨u,h,e⟩ => by rw [← e,inv_inv];exact h,fun h => ⟨_,h,inv_inv _⟩⟩

def endBits (s r t k : ℕ) := r+(budget s r t+(r+localBits s r t)*k)
def cycleBits (s r t k : ℕ) := correctedBits r (localBits s r t) k

theorem Through.positive {S : Type} [AddCommGroup S] [Finite S]
    {σ : Aut D → S} {τ : (Mat r)ˣ → S}
    (e : Through t m X D u) (f : Signs σ) (b : Nat.card S ≤ 2^k)
    (c : ∀ v, Acts X D v → ∀ w, τ (v*val D w) = τ v + σ w) (p : τ u=0) :
    ∃ (v : (Mat r)ˣ) (l : List (Aut D)), Acts X D v ∧ Size (endBits s r t k) v ∧
      τ v=0 ∧ l.length=m ∧
      (∀ w ∈ l, σ w=0 ∧ Size (cycleBits s r t k) (val D w)) ∧ v * val D l.prod = u := by
  obtain ⟨v,q,h,w,d,a,j⟩ := e.split
  obtain ⟨l,len,z,rw'⟩ := as_aut D q a
  rw [← rw'] at j
  have y : σ (reverse l).prod + τ v = 0 := by
    rw [reverse_prod,f.inv,add_comm,← c v h,j,p]
  have hl : ∀ x ∈ reverse l, Size (localBits s r t) (val D x) := by
    intro x i
    have p := (z _ ((reverse_mem l _).mp i)).inv
    rwa [map_inv,inv_inv] at p
  obtain ⟨L,u',pl,hg,u0,u1,jp⟩ := correct f b y
  refine ⟨v * val D u'⁻¹,reverse L,h.mul (u'⁻¹).property,?_,?_,?_,?_,?_⟩
  · rw [map_inv];exact w.mul (u0.size hl).inv
  · rw [c _ h,f.inv,add_comm,u1]
  · simp [reverse,pl,len,d]
  · intro x i
    obtain ⟨g,s⟩ := hg _ ((reverse_mem L x).mp i)
    have a := (s.size hl).inv
    rw [map_inv,inv_inv] at a
    exact ⟨(f.inv _).symm.trans g,a⟩
  · rw [reverse_prod] at jp
    rw [reverse_prod,mul_assoc,← map_mul,← _root_.mul_inv_rev,jp,inv_inv,j]

end WilliamsSSE.Paper.Frames
end
