import Paper.LagNumerical

/-!
# Arithmetic check of the compressed calculation following Theorem 21.2

The two coordinates are the coefficient and the exponent of a bound
in the variable N+1. The arithmetic here evaluates the printed rows.
The source inequalities are proved independently in LagEnvelope and
its continuations. They end with the same two coordinates.
-/
set_option autoImplicit false
namespace WilliamsSSE.Paper.ShortLag.Numerics

structure Entry where
  coefficient : ℕ
  degree : ℕ

scoped instance (m : ℕ) : OfNat Entry m := ⟨⟨m, 0⟩⟩
scoped instance : Add Entry := ⟨fun u v =>
  ⟨u.coefficient + v.coefficient, max u.degree v.degree⟩⟩
scoped instance : Mul Entry := ⟨fun u v =>
  ⟨u.coefficient * v.coefficient, u.degree + v.degree⟩⟩
scoped instance : Pow Entry ℕ := ⟨fun u k =>
  ⟨u.coefficient ^ k, u.degree * k⟩⟩

def rowx : Entry := ⟨1, 1⟩

theorem rowx_value : rowx = ⟨1, 1⟩ := rfl

def rows : Entry :=
  4 * rowx ^ 2

theorem rows_value : rows = ⟨4, 2⟩ := by
  simp only [rows, rowx_value]
  rfl

def rowj : Entry :=
  32 * rowx ^ 5 + 80 * rowx ^ 4 + 44 * rowx ^ 3 + 34 * rowx ^ 2 + 12 * rowx

theorem rowj_value : rowj = ⟨202, 5⟩ := by
  simp only [rowj, rowx_value]
  rfl

def rowB : Entry :=
  192 * rowx ^ 4 + 160 * rowx ^ 3 + 100 * rowx ^ 2 + rowj + 10 * rowx + 5

theorem rowB_value : rowB = ⟨669, 5⟩ := by
  simp only [rowB, rowx_value, rowj_value]
  rfl

def rowa : Entry :=
  rows ^ 2 + (rowB + 3) * rows + 2 * rowB + 2 * rowx + 1

theorem rowa_value : rowa = ⟨4045, 7⟩ := by
  simp only [rowa, rows_value, rowB_value, rowx_value]
  rfl

def rowp : Entry :=
  32 * rowx ^ 5 + 96 * rowx ^ 4 + 84 * rowx ^ 3 + 56 * rowx ^ 2 + 35 * rowx + 5

theorem rowp_value : rowp = ⟨308, 5⟩ := by
  simp only [rowp, rowx_value]
  rfl

def rowb : Entry :=
  rows ^ 2 + (rowB + 3) * rows + rowp + 2 * rowx + 1

theorem rowb_value : rowb = ⟨3015, 7⟩ := by
  simp only [rowb, rows_value, rowB_value, rowp_value, rowx_value]
  rfl

def rowr : Entry :=
  rowB + rowp + 2 * rowx

theorem rowr_value : rowr = ⟨979, 5⟩ := by
  simp only [rowr, rowB_value, rowp_value, rowx_value]
  rfl

def rowv : Entry :=
  3 * rows + 2 * rowa

theorem rowv_value : rowv = ⟨8102, 7⟩ := by
  simp only [rowv, rows_value, rowa_value]
  rfl

def rowl : Entry :=
  3 * rows ^ 2 + (3 * rowv + 10) * rows + 2 * rowv + 2

theorem rowl_value : rowl = ⟨113518, 9⟩ := by
  simp only [rowl, rows_value, rowv_value]
  rfl

def rowm : Entry :=
  2 * rows ^ 2 + (2 * rowv + 4) * rows + rowv + 1

theorem rowm_value : rowm = ⟨72967, 9⟩ := by
  simp only [rowm, rows_value, rowv_value]
  rfl

def rowc : Entry :=
  2 * rows ^ 2 + (rowv + 5) * rows + rowa + 2 * rowl + rowv + 1

theorem rowc_value : rowc = ⟨271644, 9⟩ := by
  simp only [rowc, rows_value, rowv_value, rowa_value, rowl_value]
  rfl

def rowd : Entry :=
  2 * rows ^ 2 + (rowv + 3) * rows + rowb + rowv + 1

theorem rowd_value : rowd = ⟨43570, 9⟩ := by
  simp only [rowd, rows_value, rowv_value, rowb_value]
  rfl

def rowi : Entry :=
  32 * (2 * rowx ^ 2 + 1) ^ 2

theorem rowi_value : rowi = ⟨288, 4⟩ := by
  simp only [rowi, rowx_value]
  rfl

def rowK : Entry :=
  rowx + rowx ^ 2 + rowx * rowi * (rowi + 1)

theorem rowK_value : rowK = ⟨83234, 9⟩ := by
  simp only [rowK, rowx_value, rowi_value]
  rfl

def rowL : Entry :=
  3 * rows ^ 2 + (2 * rowc + 11) * rows + 3 * rowc + 8

theorem rowL_value : rowL = ⟨2988184, 11⟩ := by
  simp only [rowL, rows_value, rowc_value]
  rfl

def roww : Entry :=
  (4 * rowL + 16) * rows ^ 2 + (10 * rowL + 41) * rows + 5 * rowL + 2 * rowj + 19

theorem roww_value : roww = ⟨325712899, 15⟩ := by
  simp only [roww, rowL_value, rows_value, rowj_value]
  rfl

def rowW : Entry :=
  (2 * rowL + 13) * rows ^ 2 + (5 * rowL + 2 * rowc + 2 * rowd + roww + 38) * rows + 2 * rowL + 4 * rowc + 4 * rowd + 2 * roww + 25

theorem rowW_value : rowW = ⟨2119422283, 17⟩ := by
  simp only [rowW, rowL_value, rows_value, rowc_value, rowd_value, roww_value]
  rfl

def rowg : Entry :=
  (2 * rowL + 8) * rows ^ 2 + (5 * rowL + rowW + 19) * rows + 2 * rowL + 3 * rowW + 6

theorem rowg_value : rowg = ⟨14997318127, 19⟩ := by
  simp only [rowg, rowL_value, rows_value, rowW_value]
  rfl

def rowZ : Entry :=
  rowg + rowj

theorem rowZ_value : rowZ = ⟨14997318329, 19⟩ := by
  simp only [rowZ, rowg_value, rowj_value]
  rfl

def rowD : Entry :=
  rows ^ 4 * (rows + 1) ^ 2 + (rowZ + 4) * rows ^ 2 * (rows + 1) + rowZ + 2

theorem rowD_value : rowD = ⟨1214782791371, 25⟩ := by
  simp only [rowD, rows_value, rowZ_value]
  rfl

def rowf : Entry :=
  rows ^ 3 + 3 * rows ^ 2 + rows + (rows + 1) * rowD

theorem rowf_value : rowf = ⟨6073913956971, 27⟩ := by
  simp only [rowf, rows_value, rowD_value]
  rfl

def rowh : Entry :=
  8 * rows ^ 2 + 4 * rows * (rowc + rowd) + 72 * rowx ^ 3 + (12 * rowx + 6) * rowf + (6 * rowx + 2) * rowZ + 50 * rows + 12 * (rowc + rowd) + 38

theorem rowh_value : rowh = ⟨109450438598540, 28⟩ := by
  simp only [rowh, rows_value, rowc_value, rowd_value, rowx_value, rowf_value, rowZ_value]
  rfl

def rowq : Entry :=
  19 * rows ^ 2 + (8 * rowa + 7 * rowb + 3 * rowh + 3 * rowl + 26) * rows + 10 * rowa + 9 * rowb + 4 * rowh + 4 * rowl + 2

theorem rowq_value : rowq = ⟨1751207019674783, 30⟩ := by
  simp only [rowq, rows_value, rowa_value, rowb_value, rowh_value, rowl_value]
  rfl

def rowy : Entry :=
  (rowZ + 2) * rows ^ 2 * (rows + 1)

theorem rowy_value : rowy = ⟨1199785466480, 25⟩ := by
  simp only [rowy, rowZ_value, rows_value]
  rfl

def rowt : Entry :=
  2 * rowy + rowK + rowx + 3

theorem rowt_value : rowt = ⟨2399571016198, 25⟩ := by
  simp only [rowt, rowy_value, rowK_value, rowx_value]
  rfl

def rowT : Entry :=
  rowy + 3 * rows + rowK + rowZ + rowx + 5

theorem rowT_value : rowT = ⟨1214782868061, 25⟩ := by
  simp only [rowT, rowy_value, rows_value, rowK_value, rowZ_value, rowx_value]
  rfl

def rowz : Entry :=
  2 * rows ^ 3 + (rowa + rowm + 16) * rows ^ 2 + (rowK + 6 * rowa + 2 * rowb + 4 * rowm + rowx + 25) * rows + 2 * rowK + 7 * rowa + 4 * rowb + 4 * rowm + 2 * rowx + 5

theorem rowz_value : rowz = ⟨3353006, 13⟩ := by
  simp only [rowz, rows_value, rowa_value, rowm_value, rowK_value, rowb_value, rowx_value]
  rfl

def rowU : Entry :=
  256 * rowx ^ 8 + 256 * rowx ^ 7 + 1280 * rowx ^ 6 + 2880 * rowx ^ 5 + 4104 * rowx ^ 4 + 2764 * rowx ^ 3 + 1096 * rowx ^ 2 + 246 * rowx + 27

theorem rowU_value : rowU = ⟨12909, 8⟩ := by
  simp only [rowU, rowx_value]
  rfl

def rowV : Entry :=
  8 * rowx ^ 2 + 14 * rowx + 5

theorem rowV_value : rowV = ⟨27, 2⟩ := by
  simp only [rowV, rowx_value]
  rfl

def rowA : Entry :=
  (80 * rowx ^ 2 + 26 * rowx) * rowU + 96 * rowx ^ 5 + 256 * rowx ^ 4 + 144 * rowx ^ 3 + 172 * rowx ^ 2 + 80 * rowx

theorem rowA_value : rowA = ⟨1369102, 10⟩ := by
  simp only [rowA, rowx_value, rowU_value]
  rfl

def rowH : Entry :=
  (80 * rowx ^ 2 + 26 * rowx) * rowV + 2 * rowx

theorem rowH_value : rowH = ⟨2864, 4⟩ := by
  simp only [rowH, rowx_value, rowV_value]
  rfl

def rowS : Entry :=
  rowA + rowH * (rowb + rowr + rowz + 1)

theorem rowS_value : rowS = ⟨9615819966, 17⟩ := by
  simp only [rowS, rowA_value, rowH_value, rowb_value, rowr_value, rowz_value]
  rfl

def rowF : Entry :=
  rowA + rowH * (rowq + rowr)

theorem rowF_value : rowF = ⟨5015456904352751470, 34⟩ := by
  simp only [rowF, rowA_value, rowH_value, rowq_value, rowr_value]
  rfl

def rowJ : Entry :=
  rowF + rowS + rowt + 2

theorem rowJ_value : rowJ = ⟨5015459313539587636, 34⟩ := by
  simp only [rowJ, rowF_value, rowS_value, rowt_value]
  rfl

def rowE : Entry :=
  9 * rowx ^ 2 + 2 * rowJ + 2 * rowT + 5 * rowx + 13

theorem rowE_value : rowE = ⟨10030921056644911421, 34⟩ := by
  simp only [rowE, rowx_value, rowJ_value, rowT_value]
  rfl

theorem covers (N : ℕ) :
    polynomial N ≤ rowE.coefficient * (N+1)^rowE.degree := by
  rw [rowE_value]
  exact coefficient_bound N

end WilliamsSSE.Paper.ShortLag.Numerics
