import Paper.PosLagReverse
import Paper.PosLagColumns

/-! # A finite test for a prescribed rectangle, uniform over all admissible pivots -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.PosLag
open Matrix Williams.Components Williams.PositiveDelay
open WilliamsSSE.Paper.Pivot (Z small_inverse inverseBits)
variable {m n a b t d k l h r u v : ℕ} {δ : ℤ}
  {A : Matrix (Fin m) (Fin m) ℕ} {B : Matrix (Fin n) (Fin n) ℕ}
  {R Y : Z m n} {W V : Z n m}

def frontBits (n b r : ℕ) := n+(r+(n+b)*n)

theorem front_small (g : Pivot.Small b (ints B)) (h : Pivot.Small r R) :
    Pivot.Small (frontBits n b r) (trimmed B R) := by
  rw [trimmed,Fintype.card_fin]
  exact h.mul (g.pow n)

def Test (A : Matrix (Fin m) (Fin m) ℕ) (B : Matrix (Fin n) (Fin n) ℕ)
    (R : Z m n) (W : Z n m) (δ : ℤ) (t : ℕ) :=
  let Y := trimmed B R
  let V := reverse A B W δ t
  Signed (ints A) (ints B) Y V (lag m n t) ∧ Columns A Y ∧ Columns B V

theorem criterion (f : Pivot.Small a (ints A)) (g : Pivot.Small b (ints B))
    (h : Pivot.Small t (trimmed B R)) (p : PivotData (trimmed B R) W δ t) :
    Possible A B R ↔ Test A B R W δ t := by
  constructor
  · rintro ⟨k,l,_,z⟩
    obtain ⟨V,s,j⟩ := z.signed
    have q := p.signed s
    obtain ⟨u,v,i,o⟩ := change_reverse s q (good_ints _) j
    exact ⟨q,accepts f h i,accepts g (p.size f g) o⟩
  rintro ⟨s,j,y⟩
  have z := realize s (uniform f h j) (uniform g (p.size f g) y)
  exact ⟨_,_,by unfold lag right;omega,z⟩

def forward (m n a t : ℕ) := n + Orbit.stop m a t
def length (m n a b t : ℕ) :=
  Orbit.stop m a t + Orbit.stop n b (numeratorBits m n t a b) + lag m n t

theorem length_pos (m n a b t : ℕ) : 0 < length m n a b t := by
  unfold length lag right
  omega

theorem designated (f : Pivot.Small a (ints A)) (g : Pivot.Small b (ints B))
    (h : Pivot.Small t (trimmed B R)) (y : Possible A B R) :
    At A B R (forward m n a t) (length m n a b t) := by
  obtain ⟨W,δ,p⟩ := choose_pivot h
  obtain ⟨s,j,e⟩ := (criterion f g h p).mp y
  exact realize s (uniform f h j) (uniform g (p.size f g) e)

end WilliamsSSE.Paper.PosLag
