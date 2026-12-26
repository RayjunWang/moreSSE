import Paper.CentralSeptic

/-! # Triangular certificates of the five determinant signs -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat)
open Matrix Polynomial NumberField

namespace Model7

def noBelow (M : ZMat 7) : Bool :=
  (List.finRange 7).all fun i => (List.finRange 7).all fun j => decide (j < i → M i j = 0)

theorem triangular (M L U : ZMat 7)
    (a : noBelow Lᵀ = true) (b : noBelow U = true)
    (c : L*M=U) (d : (∏ i, L i i) ≠ 0)
    (e : (∏ i, U i i) = -(∏ i, L i i)) : M.det = -1 := by
  simp only [noBelow,List.all_eq_true,List.mem_finRange,true_implies,decide_eq_true_eq] at a b
  apply mul_left_cancel₀ (show L.det ≠ 0 from by
    rw [det_of_isLowerTriangular L (fun i j t => a j i t)]; exact d)
  rw [← det_mul,c,det_of_isUpperTriangular (M:=U) (fun i j t => b i j t),
    det_of_isLowerTriangular L (fun i j t => a j i t),mul_neg_one,e]

def elim1 : ZMat 7 :=
  !![1,0,0,0,0,0,0;
     -6861,-1051,0,0,0,0,0;
     -3323176,-12312831,13714763,0,0,0,0;
     -449195290,-4789280388,10346428724,-6343021017,0,0,0;
     802344638796,-12390075747963,12864396257004,-2034523145802,1769582594981,0,0;
     361300788036,-4788330138507,3187654144200,2712286282980,783021131690,-499567053849,0;
     54139389748,-42619831537,28322997112,-77830917636,5894074438,10964361445,-8038952824]

def upper1 : ZMat 7 :=
  !![-1051,864,-5630,-1968,-115476,9198,32742;
     0,-13714763,37719366,7684112,911751159,-80080077,-232802826;
     0,0,-6343021017,449195290,-118182094674,12768804387,-2591510931;
     0,0,0,-1769582594981,-2883676219260,-3550570013646,-2552999423760;
     0,0,0,0,-499567053849,28037209399,828912548407;
     0,0,0,0,0,8038952824,433032490627;
     0,0,0,0,0,0,1]


def elim2 : ZMat 7 :=
  !![1,0,0,0,0,0,0;
     -181256,219661,0,0,0,0,0;
     -102074806,-173718895,317701201,0,0,0,0;
     -1487681914102,827194901659,-871924992231,1932075771332,0,0,0;
     -49334030700020,44114207109650,-27130853299425,80466372253331,-48367861560371,0,0;
     180339741413812,183460475441896,16425733857144,156351678781837,-2929973606383352,437471048116013,0;
     24255694,21763792,13962074,22330893,-130846150,34170547,-47986498]

def upper2 : ZMat 7 :=
  !![219661,232591,278375,213896,1210500,113004,369489;
     0,635402402,634032651,216159887,1959794241,210072159,667234902;
     0,0,966037885666,743840957051,1982440622823,109153138452,647277283221;
     0,0,0,-48367861560371,-398858509085235,-116605842564030,-124793274195963;
     0,0,0,0,-3062297336812091,-1011386707535523,-955931510932976;
     0,0,0,0,0,-6855214,8300989;
     0,0,0,0,0,0,1]


def elim3 : ZMat 7 :=
  !![1,0,0,0,0,0,0;
     -56101,66468,0,0,0,0,0;
     -98433561,318874868,-211014240,0,0,0,0;
     51906373457,-22465776388,507237180235,-561322754371,0,0,0;
     15434227726643,-238280685175332,247529329514241,-39262882222545,34030248225784,0,0;
     -98442201401350,1233731802873159,-634274823405702,-1065658801485993,-212135488831415,181097698006422,0;
     63022630,16626657,-65304036,-28774089,-1032835,5545476,-9901410]

def upper3 : ZMat 7 :=
  !![199404,210020,247189,194643,988968,111909,285894;
     0,-70338080,92059271,11327997,2729517144,-277342833,-1286233758;
     0,0,561322754371,51906373457,10607642811384,-946013775573,361922585802;
     0,0,0,-68060496451568,-110638632102711,-136680756658464,-98896536676806;
     0,0,0,0,90548849003211,-44291714923968,-256521155664362;
     0,0,0,0,0,-9901410,-68682317;
     0,0,0,0,0,0,-1]

theorem det1 : X1.det = -1 :=
  triangular _ elim1 upper1 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem det2 : X2.det = -1 :=
  triangular _ elim2 upper2 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem det3 : X3.det = -1 :=
  triangular _ elim3 upper3 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem all_determinants :
    X0.det = -1 ∧ X1.det = -1 ∧ X2.det = -1 ∧ X3.det = -1 ∧ X4.det = -1 := by
  have h : X0 = ints A := by decide +kernel
  have m : X4 = -1 := by decide +kernel
  exact ⟨h.symm ▸ det_A,det1,det2,det3,by rw [m,det_neg,det_one]; norm_num⟩

end Model7

end WilliamsSSE.Paper.Central
end
