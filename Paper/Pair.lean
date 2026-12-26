import Paper.Round

/-!
# Exact joint distribution for two adjacent openings

We first rotate the uniform coins, then replace the unobserved mask by
the next announced residual. The missing commitment is a parameter of the
identity, so it cannot be mistaken for part of the exactly simulated law.
-/
set_option autoImplicit false
namespace SSEID.Protocol
open Game Codec Binding
noncomputable section
open scoped Classical

instance shares_finite (p : Params) : Fintype (Share p) := inferInstance
instance masks_finite (p : Params) : Fintype (Mask p) := inferInstance
instance core_finite (p : Params) : Fintype (CoreCoins p) := inferInstance
instance coins_finite (p : Params) : Fintype (Coins p) := inferInstance

variable (p : Params) (P : Public p) (G : Generator p) (D : VerifierString p)

def orient (i : Position) (x : Share p) : Equiv.Perm (Coins p) :=
  let s := match i with
    | .first => Equiv.refl _
    | .second => rotatePair x
    | .third => (rotatePair x).symm
  (s.prodCongr (rotate i)).prodCongr (rotate i)

theorem orient_openings (i : Position) (x : Share p) (c : Coins p) :
    openings p x (orient p i x c) = rotate i (openings p x c) := by
  cases i with
  | first => rfl
  | second =>
    have h : x - c.1.1.2 - (x - c.1.1.1 - c.1.1.2) = c.1.1.1 := by abel
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext (Prod.ext h rfl) rfl))
  | third =>
    have h : x - (x - c.1.1.1 - c.1.1.2) - c.1.1.1 = c.1.1.2 := by abel
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext (Prod.ext h rfl) rfl))

def frame (i : Position) (u v : Opening p) (a b c : Mask p) (pad : Pad p) : Frame p :=
  (((rotate i).symm (commitOpen p G D u,commitOpen p G D v,pad),
     (rotate i).symm (a,b,c)),(u,v))

def localFrame (i : Position) (x : Share p) (coins : Coins p) (pad : Pad p) : Frame p :=
  let v := openings p x coins
  let a := rotate i (constants p P)
  frame p G D i v.1 v.2.1
    (localY p P a.1 v.1.1 v.2.1.1)
    (localY p P a.2.1 v.2.1.1 v.2.2.1)
    (localY p P a.2.2 v.2.2.1 v.1.1) pad

theorem honest_rotate (i : Position) (x : Share p) (c : Coins p) :
    honest p P G D x i c =
      localFrame p P G D i x (orient p i x c)
        (commitOpen p G D (openings p x (orient p i x c)).2.2) := by
  unfold localFrame
  rw [orient_openings]
  cases i <;> rfl

/-- The simulated visible data, with the missing commitment left unspecified.
The third mask coin is used directly as a uniform value of the next Y. -/
def pair (i : Position) (coins : Coins p) (pad : Pad p) : Frame p :=
  let u : Opening p := ((coins.1.1.1,coins.1.2.1),coins.2.1)
  let v : Opening p := ((coins.1.1.2,coins.1.2.2.1),coins.2.2.1)
  let a := localY p P (rotate i (constants p P)).1 u.1 v.1
  let b := coins.1.2.2.2
  frame p G D i u v a b (-a-b) pad

def replaceMask (i : Position) (x : Share p) : Equiv.Perm (Coins p) :=
  (maskCoins (F p P) x (rotate i (constants p P)).2.1).prodCongr (Equiv.refl _)

def simulated (i : Position) (coins : Coins p) : Frame p :=
  pair p P G D i coins (commitment p G D 0 coins.2.2.2)

theorem constants_sum (i : Position) :
    let a := rotate i (constants p P)
    a.1 + a.2.1 + a.2.2 = F p P 0 := by
  cases i <;> simp [constants,rotate,turn]

theorem pair_identity (i : Position) (x : Share p) (hx : F p P x = 0)
    (c : Coins p) (pad : Pad p) :
    localFrame p P G D i x c pad = pair p P G D i (replaceMask p P i x c) pad := by
  let a := rotate i (constants p P)
  let y := c.1.1.1
  let z := c.1.1.2
  let r := c.1.2.1
  let s := c.1.2.2.1
  let t := c.1.2.2.2
  have he := third_forced (quadratic p P) x y z a.1 a.2.1 a.2.2 r s t hx
    (constants_sum p P i)
  exact congrArg
    (fun u => frame p G D i (openings p x c).1 (openings p x c).2.1
      (ans (F p P) a.1 y z r s)
      (ans (F p P) a.2.1 z (x-y-z) s t) u pad) he

/-- Erase only the missing commitment, leaving the other two commitments,
both openings and all three residual vectors in the observation. -/
def observed (i : Position) (v : Frame p) : Frame p :=
  let cs := rotate i v.1.1
  (((rotate i).symm (cs.1,cs.2.1,0),v.1.2),v.2)

theorem erase_local (i : Position) (x : Share p) (c : Coins p) (pad : Pad p) :
    observed p i (localFrame p P G D i x c pad) = localFrame p P G D i x c 0 := by
  cases i <;> rfl

theorem erase_simulated (i : Position) (c : Coins p) :
    observed p i (simulated p P G D i c) = pair p P G D i c 0 := by
  cases i <;> rfl

/-- Equality of the two laws against every rational test. -/
theorem exact_marginal (i : Position) (x : Share p) (hx : F p P x = 0)
    (T : Frame p → ℚ) :
    avg (fun c => T (observed p i (honest p P G D x i c))) =
    avg (fun c => T (observed p i (simulated p P G D i c))) := by
  apply avg_equiv ((orient p i x).trans (replaceMask p P i x))
  intro c
  rw [honest_rotate,erase_local,pair_identity p P G D i x hx,erase_simulated]
  rfl

theorem simulate_change (i : Position) (x : Share p) (hx : F p P x = 0)
    (T : Frame p → ℚ) :
    avg (fun c => T (localFrame p P G D i x c (commitment p G D 0 c.2.2.2))) =
      avg (fun c => T (simulated p P G D i c)) := by
  apply avg_equiv (replaceMask p P i x)
  intro c
  rw [pair_identity p P G D i x hx]
  rfl

end
end SSEID.Protocol
