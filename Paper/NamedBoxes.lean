import Paper.NamedActionGroup
import Paper.LagTests

/-! # Finite lag boxes for computing all periodic characters -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Named
open Williams Williams.PositiveDelay Williams.Components Stationary Matrix
open WilliamsSSE.Signed (Mat Chain)
variable {m n p k j q i N c d : ℕ} {A : Mat m m} {B : Mat n n} {D₁ : Mat p p}
  {U : Mat m n} {V : Mat n m} {P : Mat n p}
  {X : ZMat m n} {Y : ZMat n m} {Z : ZMat n p} {u v : SG.Vector N}
open Williams.LagSearch
variable {K : ℕ}

/-- A charge and the exact delay used to compute it. -/
structure Reader (N : ℕ) where
  clock : {m : ℕ} → Mat m m → SG.Vector N
  lag : ∀ {m n k : ℕ} {A : Mat m m} {B : Mat n n} {U : Mat m n} {V : Mat n m},
    Lag A B U V k → ℕ × SG.Vector N
  exact_clock : ∀ {m} (A : Mat m m), clock A = timeValue A N
  exact_lag : ∀ {m n k : ℕ} {A : Mat m m} {B : Mat n n} {U : Mat m n} {V : Mat n m}
    (h : Lag A B U V k),
    Chain (SG.rule N) (ints A) (ints B) (ints (A^(lag h).1 * U)) (lag h).2

theorem Reader.charged (r : Reader N) (h : Lag A B U V k) :
    SG.WordCost N A B U (r.lag h).2 := ⟨_,r.exact_lag h⟩

def scan (r : Reader N) (A : Mat m m) (B : Mat n n) (K : ℕ) (t : SG.Vector N → Bool) :=
  anyYes fun x : Box (limit A B K) => anyYes fun y : Box (limit B A K) =>
    if h : lagCheck A B (K+(K+K)) (value x) (value y) = true
    then t (r.lag (lag_check_iff.mp h)).2 else false

def settings (A : Mat m m) : Linear.Parameters :=
  Linear.sizes ((m,Checks.flatten A),(m,Checks.flatten A))

def horizon (A : Mat m m) :=
  let p := settings A
  Linear.total m p.1 p.2.1 p.2.2

def distance (A : Mat m m) (B : Mat n n) :=
  ShortLag.limitAt ⟨m,A⟩ ⟨n,B⟩

end WilliamsSSE.Paper.Named
end
