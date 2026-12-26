import Paper.LagWorksheet

/-! # Numerical meaning of every displayed row of the lag calculation -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.ShortLag.Numerics

/-- This pair bounds the indicated value at the given digit count. -/
def Entry.Bounds (r : Entry) (N a : ℕ) :=
  Majorant.Upper N a r.coefficient r.degree

variable {r s : Entry} {N a b : ℕ}

theorem Entry.number (N c : ℕ) : (⟨c,0⟩ : Entry).Bounds N c :=
  Majorant.constant N c

theorem Entry.sum (h : r.Bounds N a) (g : s.Bounds N b) :
    (r+s).Bounds N (a+b) :=
  Majorant.plus h g

theorem Entry.product (h : r.Bounds N a) (g : s.Bounds N b) :
    (r*s).Bounds N (a*b) :=
  Majorant.times h g

theorem Entry.raise (h : r.Bounds N a) (k : ℕ) : (r^k).Bounds N (a^k) := by
  refine ⟨?_⟩
  change a^k ≤ r.coefficient^k * (N+1)^(r.degree*k)
  rw [pow_mul, ← mul_pow]
  exact Nat.pow_le_pow_left (Majorant.Upper.le h) _

theorem checkx (N : ℕ) : rowx.Bounds N N := Majorant.input N

def values (N : ℕ) : ℕ :=
  4 * N ^ 2

theorem checks (N : ℕ) : rows.Bounds N (values N) :=
  Entry.product (Entry.number N 4) (Entry.raise (checkx N) 2)

def valuej (N : ℕ) : ℕ :=
  32 * N ^ 5 + 80 * N ^ 4 + 44 * N ^ 3 + 34 * N ^ 2 + 12 * N

theorem checkj (N : ℕ) : rowj.Bounds N (valuej N) :=
  Entry.sum (Entry.sum (Entry.sum (Entry.sum (Entry.product (Entry.number N 32) (Entry.raise
    (checkx N) 5)) (Entry.product (Entry.number N 80) (Entry.raise (checkx N) 4))) (Entry.product
    (Entry.number N 44) (Entry.raise (checkx N) 3))) (Entry.product (Entry.number N 34)
    (Entry.raise (checkx N) 2))) (Entry.product (Entry.number N 12) (checkx N))

def valueB (N : ℕ) : ℕ :=
  192 * N ^ 4 + 160 * N ^ 3 + 100 * N ^ 2 + valuej N + 10 * N + 5

theorem checkB (N : ℕ) : rowB.Bounds N (valueB N) :=
  Entry.sum (Entry.sum (Entry.sum (Entry.sum (Entry.sum (Entry.product (Entry.number N 192)
    (Entry.raise (checkx N) 4)) (Entry.product (Entry.number N 160) (Entry.raise (checkx N) 3)))
    (Entry.product (Entry.number N 100) (Entry.raise (checkx N) 2))) (checkj N)) (Entry.product
    (Entry.number N 10) (checkx N))) (Entry.number N 5)

def valuea (N : ℕ) : ℕ :=
  values N ^ 2 + (valueB N + 3) * values N + 2 * valueB N + 2 * N + 1

theorem checka (N : ℕ) : rowa.Bounds N (valuea N) :=
  Entry.sum (Entry.sum (Entry.sum (Entry.sum (Entry.raise (checks N) 2) (Entry.product (Entry.sum
    (checkB N) (Entry.number N 3)) (checks N))) (Entry.product (Entry.number N 2) (checkB N)))
    (Entry.product (Entry.number N 2) (checkx N))) (Entry.number N 1)

def valuep (N : ℕ) : ℕ :=
  32 * N ^ 5 + 96 * N ^ 4 + 84 * N ^ 3 + 56 * N ^ 2 + 35 * N + 5

theorem checkp (N : ℕ) : rowp.Bounds N (valuep N) :=
  Entry.sum (Entry.sum (Entry.sum (Entry.sum (Entry.sum (Entry.product (Entry.number N 32)
    (Entry.raise (checkx N) 5)) (Entry.product (Entry.number N 96) (Entry.raise (checkx N) 4)))
    (Entry.product (Entry.number N 84) (Entry.raise (checkx N) 3))) (Entry.product (Entry.number N
    56) (Entry.raise (checkx N) 2))) (Entry.product (Entry.number N 35) (checkx N))) (Entry.number
    N 5)

def valueb (N : ℕ) : ℕ :=
  values N ^ 2 + (valueB N + 3) * values N + valuep N + 2 * N + 1

theorem checkb (N : ℕ) : rowb.Bounds N (valueb N) :=
  Entry.sum (Entry.sum (Entry.sum (Entry.sum (Entry.raise (checks N) 2) (Entry.product (Entry.sum
    (checkB N) (Entry.number N 3)) (checks N))) (checkp N)) (Entry.product (Entry.number N 2)
    (checkx N))) (Entry.number N 1)

def valuer (N : ℕ) : ℕ :=
  valueB N + valuep N + 2 * N

theorem checkr (N : ℕ) : rowr.Bounds N (valuer N) :=
  Entry.sum (Entry.sum (checkB N) (checkp N)) (Entry.product (Entry.number N 2) (checkx N))

def valuev (N : ℕ) : ℕ :=
  3 * values N + 2 * valuea N

theorem checkv (N : ℕ) : rowv.Bounds N (valuev N) :=
  Entry.sum (Entry.product (Entry.number N 3) (checks N)) (Entry.product (Entry.number N 2)
    (checka N))

def valuel (N : ℕ) : ℕ :=
  3 * values N ^ 2 + (3 * valuev N + 10) * values N + 2 * valuev N + 2

theorem checkl (N : ℕ) : rowl.Bounds N (valuel N) :=
  Entry.sum (Entry.sum (Entry.sum (Entry.product (Entry.number N 3) (Entry.raise (checks N) 2))
    (Entry.product (Entry.sum (Entry.product (Entry.number N 3) (checkv N)) (Entry.number N 10))
    (checks N))) (Entry.product (Entry.number N 2) (checkv N))) (Entry.number N 2)

def valuem (N : ℕ) : ℕ :=
  2 * values N ^ 2 + (2 * valuev N + 4) * values N + valuev N + 1

theorem checkm (N : ℕ) : rowm.Bounds N (valuem N) :=
  Entry.sum (Entry.sum (Entry.sum (Entry.product (Entry.number N 2) (Entry.raise (checks N) 2))
    (Entry.product (Entry.sum (Entry.product (Entry.number N 2) (checkv N)) (Entry.number N 4))
    (checks N))) (checkv N)) (Entry.number N 1)

def valuec (N : ℕ) : ℕ :=
  2 * values N ^ 2 + (valuev N + 5) * values N + valuea N + 2 * valuel N + valuev N + 1

theorem checkc (N : ℕ) : rowc.Bounds N (valuec N) :=
  Entry.sum (Entry.sum (Entry.sum (Entry.sum (Entry.sum (Entry.product (Entry.number N 2)
    (Entry.raise (checks N) 2)) (Entry.product (Entry.sum (checkv N) (Entry.number N 5)) (checks
    N))) (checka N)) (Entry.product (Entry.number N 2) (checkl N))) (checkv N)) (Entry.number N 1)

def valued (N : ℕ) : ℕ :=
  2 * values N ^ 2 + (valuev N + 3) * values N + valueb N + valuev N + 1

theorem checkd (N : ℕ) : rowd.Bounds N (valued N) :=
  Entry.sum (Entry.sum (Entry.sum (Entry.sum (Entry.product (Entry.number N 2) (Entry.raise
    (checks N) 2)) (Entry.product (Entry.sum (checkv N) (Entry.number N 3)) (checks N))) (checkb
    N)) (checkv N)) (Entry.number N 1)

def valuei (N : ℕ) : ℕ :=
  32 * (2 * N ^ 2 + 1) ^ 2

theorem checki (N : ℕ) : rowi.Bounds N (valuei N) :=
  Entry.product (Entry.number N 32) (Entry.raise (Entry.sum (Entry.product (Entry.number N 2)
    (Entry.raise (checkx N) 2)) (Entry.number N 1)) 2)

def valueK (N : ℕ) : ℕ :=
  N + N ^ 2 + N * valuei N * (valuei N + 1)

theorem checkK (N : ℕ) : rowK.Bounds N (valueK N) :=
  Entry.sum (Entry.sum (checkx N) (Entry.raise (checkx N) 2)) (Entry.product (Entry.product
    (checkx N) (checki N)) (Entry.sum (checki N) (Entry.number N 1)))

def valueL (N : ℕ) : ℕ :=
  3 * values N ^ 2 + (2 * valuec N + 11) * values N + 3 * valuec N + 8

theorem checkL (N : ℕ) : rowL.Bounds N (valueL N) :=
  Entry.sum (Entry.sum (Entry.sum (Entry.product (Entry.number N 3) (Entry.raise (checks N) 2))
    (Entry.product (Entry.sum (Entry.product (Entry.number N 2) (checkc N)) (Entry.number N 11))
    (checks N))) (Entry.product (Entry.number N 3) (checkc N))) (Entry.number N 8)

def valuew (N : ℕ) : ℕ :=
  (4 * valueL N + 16) * values N ^ 2 + (10 * valueL N + 41) * values N + 5 * valueL N + 2 * valuej
    N + 19

theorem checkw (N : ℕ) : roww.Bounds N (valuew N) :=
  Entry.sum (Entry.sum (Entry.sum (Entry.sum (Entry.product (Entry.sum (Entry.product
    (Entry.number N 4) (checkL N)) (Entry.number N 16)) (Entry.raise (checks N) 2)) (Entry.product
    (Entry.sum (Entry.product (Entry.number N 10) (checkL N)) (Entry.number N 41)) (checks N)))
    (Entry.product (Entry.number N 5) (checkL N))) (Entry.product (Entry.number N 2) (checkj N)))
    (Entry.number N 19)

def valueW (N : ℕ) : ℕ :=
  (2 * valueL N + 13) * values N ^ 2 + (5 * valueL N + 2 * valuec N + 2 * valued N + valuew N +
    38) * values N + 2 * valueL N + 4 * valuec N + 4 * valued N + 2 * valuew N + 25

theorem checkW (N : ℕ) : rowW.Bounds N (valueW N) :=
  Entry.sum (Entry.sum (Entry.sum (Entry.sum (Entry.sum (Entry.sum (Entry.product (Entry.sum
    (Entry.product (Entry.number N 2) (checkL N)) (Entry.number N 13)) (Entry.raise (checks N) 2))
    (Entry.product (Entry.sum (Entry.sum (Entry.sum (Entry.sum (Entry.product (Entry.number N 5)
    (checkL N)) (Entry.product (Entry.number N 2) (checkc N))) (Entry.product (Entry.number N 2)
    (checkd N))) (checkw N)) (Entry.number N 38)) (checks N))) (Entry.product (Entry.number N 2)
    (checkL N))) (Entry.product (Entry.number N 4) (checkc N))) (Entry.product (Entry.number N 4)
    (checkd N))) (Entry.product (Entry.number N 2) (checkw N))) (Entry.number N 25)

def valueg (N : ℕ) : ℕ :=
  (2 * valueL N + 8) * values N ^ 2 + (5 * valueL N + valueW N + 19) * values N + 2 * valueL N + 3
    * valueW N + 6

theorem checkg (N : ℕ) : rowg.Bounds N (valueg N) :=
  Entry.sum (Entry.sum (Entry.sum (Entry.sum (Entry.product (Entry.sum (Entry.product
    (Entry.number N 2) (checkL N)) (Entry.number N 8)) (Entry.raise (checks N) 2)) (Entry.product
    (Entry.sum (Entry.sum (Entry.product (Entry.number N 5) (checkL N)) (checkW N)) (Entry.number
    N 19)) (checks N))) (Entry.product (Entry.number N 2) (checkL N))) (Entry.product
    (Entry.number N 3) (checkW N))) (Entry.number N 6)

def valueZ (N : ℕ) : ℕ :=
  valueg N + valuej N

theorem checkZ (N : ℕ) : rowZ.Bounds N (valueZ N) :=
  Entry.sum (checkg N) (checkj N)

def valueD (N : ℕ) : ℕ :=
  values N ^ 4 * (values N + 1) ^ 2 + (valueZ N + 4) * values N ^ 2 * (values N + 1) + valueZ N +
    2

theorem checkD (N : ℕ) : rowD.Bounds N (valueD N) :=
  Entry.sum (Entry.sum (Entry.sum (Entry.product (Entry.raise (checks N) 4) (Entry.raise
    (Entry.sum (checks N) (Entry.number N 1)) 2)) (Entry.product (Entry.product (Entry.sum (checkZ
    N) (Entry.number N 4)) (Entry.raise (checks N) 2)) (Entry.sum (checks N) (Entry.number N 1))))
    (checkZ N)) (Entry.number N 2)

def valuef (N : ℕ) : ℕ :=
  values N ^ 3 + 3 * values N ^ 2 + values N + (values N + 1) * valueD N

theorem checkf (N : ℕ) : rowf.Bounds N (valuef N) :=
  Entry.sum (Entry.sum (Entry.sum (Entry.raise (checks N) 3) (Entry.product (Entry.number N 3)
    (Entry.raise (checks N) 2))) (checks N)) (Entry.product (Entry.sum (checks N) (Entry.number N
    1)) (checkD N))

def valueh (N : ℕ) : ℕ :=
  8 * values N ^ 2 + 4 * values N * (valuec N + valued N) + 72 * N ^ 3 + (12 * N + 6) * valuef N +
    (6 * N + 2) * valueZ N + 50 * values N + 12 * (valuec N + valued N) + 38

theorem checkh (N : ℕ) : rowh.Bounds N (valueh N) :=
  Entry.sum (Entry.sum (Entry.sum (Entry.sum (Entry.sum (Entry.sum (Entry.sum (Entry.product
    (Entry.number N 8) (Entry.raise (checks N) 2)) (Entry.product (Entry.product (Entry.number N
    4) (checks N)) (Entry.sum (checkc N) (checkd N)))) (Entry.product (Entry.number N 72)
    (Entry.raise (checkx N) 3))) (Entry.product (Entry.sum (Entry.product (Entry.number N 12)
    (checkx N)) (Entry.number N 6)) (checkf N))) (Entry.product (Entry.sum (Entry.product
    (Entry.number N 6) (checkx N)) (Entry.number N 2)) (checkZ N))) (Entry.product (Entry.number N
    50) (checks N))) (Entry.product (Entry.number N 12) (Entry.sum (checkc N) (checkd N))))
    (Entry.number N 38)

def valueq (N : ℕ) : ℕ :=
  19 * values N ^ 2 + (8 * valuea N + 7 * valueb N + 3 * valueh N + 3 * valuel N + 26) * values N
    + 10 * valuea N + 9 * valueb N + 4 * valueh N + 4 * valuel N + 2

theorem checkq (N : ℕ) : rowq.Bounds N (valueq N) :=
  Entry.sum (Entry.sum (Entry.sum (Entry.sum (Entry.sum (Entry.sum (Entry.product (Entry.number N
    19) (Entry.raise (checks N) 2)) (Entry.product (Entry.sum (Entry.sum (Entry.sum (Entry.sum
    (Entry.product (Entry.number N 8) (checka N)) (Entry.product (Entry.number N 7) (checkb N)))
    (Entry.product (Entry.number N 3) (checkh N))) (Entry.product (Entry.number N 3) (checkl N)))
    (Entry.number N 26)) (checks N))) (Entry.product (Entry.number N 10) (checka N)))
    (Entry.product (Entry.number N 9) (checkb N))) (Entry.product (Entry.number N 4) (checkh N)))
    (Entry.product (Entry.number N 4) (checkl N))) (Entry.number N 2)

def valuey (N : ℕ) : ℕ :=
  (valueZ N + 2) * values N ^ 2 * (values N + 1)

theorem checky (N : ℕ) : rowy.Bounds N (valuey N) :=
  Entry.product (Entry.product (Entry.sum (checkZ N) (Entry.number N 2)) (Entry.raise (checks N)
    2)) (Entry.sum (checks N) (Entry.number N 1))

def valuet (N : ℕ) : ℕ :=
  2 * valuey N + valueK N + N + 3

theorem checkt (N : ℕ) : rowt.Bounds N (valuet N) :=
  Entry.sum (Entry.sum (Entry.sum (Entry.product (Entry.number N 2) (checky N)) (checkK N))
    (checkx N)) (Entry.number N 3)

def valueT (N : ℕ) : ℕ :=
  valuey N + 3 * values N + valueK N + valueZ N + N + 5

theorem checkT (N : ℕ) : rowT.Bounds N (valueT N) :=
  Entry.sum (Entry.sum (Entry.sum (Entry.sum (Entry.sum (checky N) (Entry.product (Entry.number N
    3) (checks N))) (checkK N)) (checkZ N)) (checkx N)) (Entry.number N 5)

def valuez (N : ℕ) : ℕ :=
  2 * values N ^ 3 + (valuea N + valuem N + 16) * values N ^ 2 + (valueK N + 6 * valuea N + 2 *
    valueb N + 4 * valuem N + N + 25) * values N + 2 * valueK N + 7 * valuea N + 4 * valueb N + 4
    * valuem N + 2 * N + 5

theorem checkz (N : ℕ) : rowz.Bounds N (valuez N) :=
  Entry.sum (Entry.sum (Entry.sum (Entry.sum (Entry.sum (Entry.sum (Entry.sum (Entry.sum
    (Entry.product (Entry.number N 2) (Entry.raise (checks N) 3)) (Entry.product (Entry.sum
    (Entry.sum (checka N) (checkm N)) (Entry.number N 16)) (Entry.raise (checks N) 2)))
    (Entry.product (Entry.sum (Entry.sum (Entry.sum (Entry.sum (Entry.sum (checkK N)
    (Entry.product (Entry.number N 6) (checka N))) (Entry.product (Entry.number N 2) (checkb N)))
    (Entry.product (Entry.number N 4) (checkm N))) (checkx N)) (Entry.number N 25)) (checks N)))
    (Entry.product (Entry.number N 2) (checkK N))) (Entry.product (Entry.number N 7) (checka N)))
    (Entry.product (Entry.number N 4) (checkb N))) (Entry.product (Entry.number N 4) (checkm N)))
    (Entry.product (Entry.number N 2) (checkx N))) (Entry.number N 5)

def valueU (N : ℕ) : ℕ :=
  256 * N ^ 8 + 256 * N ^ 7 + 1280 * N ^ 6 + 2880 * N ^ 5 + 4104 * N ^ 4 + 2764 * N ^ 3 + 1096 * N
    ^ 2 + 246 * N + 27

theorem checkU (N : ℕ) : rowU.Bounds N (valueU N) :=
  Entry.sum (Entry.sum (Entry.sum (Entry.sum (Entry.sum (Entry.sum (Entry.sum (Entry.sum
    (Entry.product (Entry.number N 256) (Entry.raise (checkx N) 8)) (Entry.product (Entry.number N
    256) (Entry.raise (checkx N) 7))) (Entry.product (Entry.number N 1280) (Entry.raise (checkx N)
    6))) (Entry.product (Entry.number N 2880) (Entry.raise (checkx N) 5))) (Entry.product
    (Entry.number N 4104) (Entry.raise (checkx N) 4))) (Entry.product (Entry.number N 2764)
    (Entry.raise (checkx N) 3))) (Entry.product (Entry.number N 1096) (Entry.raise (checkx N) 2)))
    (Entry.product (Entry.number N 246) (checkx N))) (Entry.number N 27)

def valueV (N : ℕ) : ℕ :=
  8 * N ^ 2 + 14 * N + 5

theorem checkV (N : ℕ) : rowV.Bounds N (valueV N) :=
  Entry.sum (Entry.sum (Entry.product (Entry.number N 8) (Entry.raise (checkx N) 2))
    (Entry.product (Entry.number N 14) (checkx N))) (Entry.number N 5)

def valueA (N : ℕ) : ℕ :=
  (80 * N ^ 2 + 26 * N) * valueU N + 96 * N ^ 5 + 256 * N ^ 4 + 144 * N ^ 3 + 172 * N ^ 2 + 80 * N

theorem checkA (N : ℕ) : rowA.Bounds N (valueA N) :=
  Entry.sum (Entry.sum (Entry.sum (Entry.sum (Entry.sum (Entry.product (Entry.sum (Entry.product
    (Entry.number N 80) (Entry.raise (checkx N) 2)) (Entry.product (Entry.number N 26) (checkx
    N))) (checkU N)) (Entry.product (Entry.number N 96) (Entry.raise (checkx N) 5)))
    (Entry.product (Entry.number N 256) (Entry.raise (checkx N) 4))) (Entry.product (Entry.number
    N 144) (Entry.raise (checkx N) 3))) (Entry.product (Entry.number N 172) (Entry.raise (checkx
    N) 2))) (Entry.product (Entry.number N 80) (checkx N))

def valueH (N : ℕ) : ℕ :=
  (80 * N ^ 2 + 26 * N) * valueV N + 2 * N

theorem checkH (N : ℕ) : rowH.Bounds N (valueH N) :=
  Entry.sum (Entry.product (Entry.sum (Entry.product (Entry.number N 80) (Entry.raise (checkx N)
    2)) (Entry.product (Entry.number N 26) (checkx N))) (checkV N)) (Entry.product (Entry.number N
    2) (checkx N))

def valueS (N : ℕ) : ℕ :=
  valueA N + valueH N * (valueb N + valuer N + valuez N + 1)

theorem checkS (N : ℕ) : rowS.Bounds N (valueS N) :=
  Entry.sum (checkA N) (Entry.product (checkH N) (Entry.sum (Entry.sum (Entry.sum (checkb N)
    (checkr N)) (checkz N)) (Entry.number N 1)))

def valueF (N : ℕ) : ℕ :=
  valueA N + valueH N * (valueq N + valuer N)

theorem checkF (N : ℕ) : rowF.Bounds N (valueF N) :=
  Entry.sum (checkA N) (Entry.product (checkH N) (Entry.sum (checkq N) (checkr N)))

def valueJ (N : ℕ) : ℕ :=
  valueF N + valueS N + valuet N + 2

theorem checkJ (N : ℕ) : rowJ.Bounds N (valueJ N) :=
  Entry.sum (Entry.sum (Entry.sum (checkF N) (checkS N)) (checkt N)) (Entry.number N 2)

def valueE (N : ℕ) : ℕ :=
  9 * N ^ 2 + 2 * valueJ N + 2 * valueT N + 5 * N + 13

theorem checkE (N : ℕ) : rowE.Bounds N (valueE N) :=
  Entry.sum (Entry.sum (Entry.sum (Entry.sum (Entry.product (Entry.number N 9) (Entry.raise
    (checkx N) 2)) (Entry.product (Entry.number N 2) (checkJ N))) (Entry.product (Entry.number N
    2) (checkT N))) (Entry.product (Entry.number N 5) (checkx N))) (Entry.number N 13)


def valuePS (N : ℕ) := valueU N + valueV N * (valueb N + valuer N + valuez N + 1)

def valuePF (N : ℕ) := valueU N + valueV N * (valueq N + valuer N)

end WilliamsSSE.Paper.ShortLag.Numerics
