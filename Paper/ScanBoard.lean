import Paper.ResidueUpper

/-! # One Schur scan of a signed bipartite step -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Scan
open Williams Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open WilliamsSSE.Paper.Residues
open Williams.Layer Symbols Layers Matrix Finset
open scoped Fin.CommRing Fin.NatCast
variable {N d m n j p q k s r l : ℕ} {R : Type} [CommRing R]
    {x y z t a b : RingAt N} {h : 0 < N}

structure Board (l N : ℕ) where
  a : Fin l → Fin l → RingAt N
  b : Fin l → RingAt N
  c : Fin l → RingAt N
  e : RingAt N

variable {F : Board l N} {U : RingAt N}

def start (N : ℕ) (R : Matrix (Fin n) (Fin l) ℤ) (S : Matrix (Fin l) (Fin n) ℤ)
    (i : Fin n) : Board l N where
  a k j := (if k=j then 1 else 0) - tau N *
    ∑ u : Fin n, if u < i then (S k u : RingAt N)*R u j else 0
  b k := -(tau N * S k i)
  c k := -(R i k : RingAt N)
  e := 1

def recip (x : RingAt N) := geometric (1-x) N

theorem recip_one (h : 0 < N) : recip (1 : RingAt N) = 1 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [recip,sub_self,geometric,zero_mul,add_zero]

theorem reciprocal (g : aug h x = 1) : x * recip x = 1 := by
  have e : Permitted h (1-x) 1 := by simp [Permitted,g]
  have v := e.unit
  rw [Residues.inv,mul_one,sub_sub_cancel] at v
  exact v

theorem aug_recip (g : aug h x = 1) : aug h (recip x) = 1 := by
  have e := congrArg (aug h) (reciprocal g)
  rwa [map_mul,map_one,g,one_mul] at e

def step (F : Board l N) (k : Fin l) : Board l N :=
  let u := recip (F.a k k)
  ⟨fun i j => F.a i j - F.a i k * u * F.a k j,
   fun i => F.b i - F.a i k * u * F.b k,
   fun j => F.c j - F.c k * u * F.a k j,
   F.e - F.c k * u * F.b k⟩

def through (F : Board l N) : ℕ → Board l N
  | 0 => F
  | k+1 => if g : k < l then step (through F k) ⟨k,g⟩ else through F k

theorem through_succ (F : Board l N) (g : k < l) :
    through F (k+1) = step (through F k) ⟨k,g⟩ := by rw [through,dif_pos g]

end WilliamsSSE.Paper.Scan
end
