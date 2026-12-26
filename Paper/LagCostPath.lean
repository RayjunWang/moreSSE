import Paper.LagAccounting
import Mathlib.Tactic.Ring

/-! # From integral representatives to the common precision -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.ShortLag.Numerics.Charges

def cap (s t : ℕ) := coeff s t+2*t
def transition (s r t : ℕ) := cap s ((2*r+7)*s+r+t+2)

theorem cap_cost (s t : ℕ) : Forms.capBits s t = cap s t := by
  unfold Forms.capBits Forms.gridBits cap coeff
  ring

theorem step_cost (s r t : ℕ) : Local.transitionBits s r t = transition s r t := by
  unfold Local.transitionBits Forms.sizeBits transition
  rw [cap_cost]
  congr 1
  ring

variable (x : ℕ)

def room := 3*values x + 2*(valuec x+valued x) + 6
def move (t : ℕ) := transition (values x) (valueL x) t

theorem room_cost : Corner.roomBits (values x) (values x) (valuec x) (valued x) = room x := by
  unfold Corner.roomBits Forms.workBits room
  ring

theorem limit : valueL x = 5*values x+coeff (values x) (2*values x+2*valuec x) +
    3*(values x+valuec x+1)+4 := by
  unfold valueL coeff
  ring

theorem radius : valuew x = valueL x+values x+2*(valuej x+move x 1)+5 := by
  unfold valuew move transition cap coeff
  ring

theorem box_cost : valueW x = cap (values x) (room x)+move x 1+cap (values x) (valuew x)+4 := by
  unfold valueW move transition cap coeff room
  ring

theorem graph : valueg x = valueW x+move x (valueW x)+1 := by
  unfold valueg move transition cap coeff
  ring

def equations := (values x+1)*values x^2
def localSize := 2*values x+2*valuef x+valueZ x
def lastSize := values x+valuef x+(values x+localSize x)*x
def loopSize := 2*values x+localSize x+2*(values x+localSize x)*x
def conversion := 2*values x+cap (values x) (room x)+room x

theorem kernel_size : valueD x = equations x+inverse (equations x) (valueZ x+1)+valueZ x+2 := by
  unfold valueD equations inverse
  ring

theorem budget :
    valuef x = (values x+1)*(values x^2+valueD x+values x)+values x^2 := by
  unfold valuef
  ring

theorem frame :
    valueh x = 2*(lastSize x+loopSize x+conversion x) := by
  unfold valueh lastSize loopSize localSize conversion room cap coeff values
  ring

def projected := 5*values x+2*valueb x+2*valuea x+valueh x+valuel x
def layer := 3*projected x+4*values x+2*valuea x+valueb x+2

theorem lift : valueq x = projected x+(values x+1)*layer x := by
  unfold valueq layer projected
  ring

def inverseCost (a : ℕ) := a+(2*values x+a+valuea x+1)*(values x+1)
def scale := (values x+1)+values x+(x+valueK x)+5*values x+2*(valuea x+valueb x) +
    inverseCost x (valuem x)

theorem precision : valuez x = inverseCost x (scale x) := by
  unfold valuez scale inverseCost
  ring

end WilliamsSSE.Paper.ShortLag.Numerics.Charges
