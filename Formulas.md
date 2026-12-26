# Numbered equations in the SSE manuscript

This index follows the printed equations. Each heading links to the display in the [TeX source](pdf/sse-decidability-identification.tex) and its page in the [PDF](pdf/sse-decidability-identification.pdf). The [concordance](Concordance.md) gives the surrounding statements and hypotheses.

The links open Lean definitions, intermediate calculations and proofs. Some sums are recursive and some inequalities retain explicit bounds in place of asymptotic notation. The notes record the main differences in representation. Definitions and the security assumption are identified separately.

The [statement list](Statements.lean) checks the names in this index and the concordance. The comparison between a display and its mathematical interpretation is a reading guide.

## Contents

- [Section 1 · Statement and structure of the decision](#section-1)
- [Section 2 · Stationary actions and positive graph operations](#section-2)
- [Section 3 · The finite relative character](#section-3)
- [Section 4 · Restriction to short periodic orbits](#section-4)
- [Section 5 · Matching the return at one vertex](#section-5)
- [Section 6 · Equal low terms and positive high terms](#section-6)
- [Section 7 · Lifting a prescribed isomorphism on the marks](#section-7)
- [Section 8 · A real path with fixed determinant](#section-8)
- [Section 9 · Integral approximation with an exact endpoint](#section-9)
- [Section 10 · From integral paths to positive words](#section-10)
- [Section 11 · Returning to original time and joining components](#section-11)
- [Section 12 · Selecting all component actions simultaneously](#section-12)
- [Section 15 · Counting the strong classes inside a shift equivalence class](#section-15)
- [Section 16 · An exact factorial example](#section-16)
- [Section 17 · An explicit lattice algorithm](#section-17)
- [Section 18 · An alternative test by sign-gyration](#section-18)
- [Section 19 · Evaluation by successive pivots](#section-19)
- [Section 20 · The cost of testing a given action](#section-20)
- [Section 21 · Space for the unrestricted decision](#section-21)
- [Section 22 · An SSE-based zero-knowledge identification](#section-22)

<a id="section-1"></a>

## Section 1 · Statement and structure of the decision

### [(1.1)](pdf/sse-decidability-identification.tex#L136) · Identity · [Page 2](pdf/sse-decidability-identification.pdf#page=2)

The length-zero case uses the empty products. A positive lag for that case is obtained separately.

[`WilliamsSSE.Paper.Words.Products.lag`](Paper/Products.lean#L24) · [`WilliamsSSE.Paper.Words.products_iff`](Paper/ProductsChecked.lean#L15) · [`WilliamsSSE.Paper.Words.positive_lag`](Paper/ProductsChecked.lean#L34)

### [(1.2)](pdf/sse-decidability-identification.tex#L221) · Criterion · [Page 3](pdf/sse-decidability-identification.pdf#page=3)

The level has the required tail property. The forward map is the inverse of the column action of the rectangular product.

[`WilliamsSSE.Paper.Forward.primitive`](Paper/ForwardPrescribed.lean#L28) · [`WilliamsSSE.Paper.Conjugacy.mixing_paths`](Paper/ShortCriterion.lean#L21)

<a id="section-2"></a>

## Section 2 · Stationary actions and positive graph operations

### [(2.1a)](pdf/sse-decidability-identification.tex#L642) · Identity · [Page 9](pdf/sse-decidability-identification.pdf#page=9)

Least-period counts distinguish every parallel edge and starting point.

[`WilliamsSSE.Paper.Conjugacy.fixed_count`](Paper/PeriodPaths.lean#L15) · [`WilliamsSSE.Paper.Conjugacy.divisor_sum`](Paper/PeriodPaths.lean#L19) · [`WilliamsSSE.Paper.Conjugacy.fixed_orbits`](Paper/PeriodPaths.lean#L26)

### [(2.1b)](pdf/sse-decidability-identification.tex#L649) · Bound · [Page 9](pdf/sse-decidability-identification.pdf#page=9)

The absolute error bound holds at every positive length with any admissible radius.

[`WilliamsSSE.Paper.PeriodEstimate.has_radius`](Paper/PeriodRadius.lean#L46) · [`WilliamsSSE.Paper.PeriodEstimate.orbit_estimate`](Paper/PeriodError.lean#L40)

### [(2.2)](pdf/sse-decidability-identification.tex#L746) · Equivalence · [Page 10](pdf/sse-decidability-identification.pdf#page=10)

Rows are columns for the transpose. The same level corrects the action on both sides.

[`WilliamsSSE.Paper.Stationary.Entry.eq_iff`](Paper/Dual.lean#L53) · [`WilliamsSSE.Paper.Stationary.duality`](Paper/Dual.lean#L110) · [`WilliamsSSE.Paper.Stationary.dual_composition`](Paper/Dual.lean#L123)

### [(2.3)](pdf/sse-decidability-identification.tex#L772) · Map · [Page 11](pdf/sse-decidability-identification.pdf#page=11)

The second half of an edge is followed by the first half of the next edge.

[`WilliamsSSE.Paper.Conjugacy.pivotCode`](Paper/BilateralPivot.lean#L29) · [`WilliamsSSE.Paper.Conjugacy.pivot_periodic`](Paper/BilateralPivot.lean#L47) · [`WilliamsSSE.Paper.Conjugacy.decorated_realization`](Paper/BilateralRealization.lean#L28)

### [(2.4)](pdf/sse-decidability-identification.tex#L909) · Identity · [Page 13](pdf/sse-decidability-identification.pdf#page=13)

The off-diagonal polynomials have zero constant term. The constant central matrix is multiplied by the time variable in the resolvent.

[`WilliamsSSE.Paper.Cuts.FiniteChart.entrance_series`](Paper/ChartExpansion.lean#L16) · [`WilliamsSSE.Paper.Cuts.FiniteChart.exit_series`](Paper/ChartExpansion.lean#L20) · [`WilliamsSSE.Paper.Cuts.FiniteChart.return_series`](Paper/ChartExpansion.lean#L24)

### [(2.5)](pdf/sse-decidability-identification.tex#L918) · Equivalence · [Page 13](pdf/sse-decidability-identification.pdf#page=13)

The identities hold past a finite bound. Cutting recovers every return coefficient and the boundary sequences on the tails.

[`WilliamsSSE.Paper.Cuts.FiniteChart.tails`](Paper/ChartTail.lean#L36) · [`WilliamsSSE.Paper.Cuts.FiniteChart.factor`](Paper/ChartTail.lean#L22) · [`WilliamsSSE.Paper.Cuts.FiniteChart.cut_exact`](Paper/ChartExpansion.lean#L33) · [`WilliamsSSE.Paper.Cuts.FiniteChart.existence_iff`](Paper/ChartFinite.lean#L36)

### [(2.6)](pdf/sse-decidability-identification.tex#L926) · Construction · [Page 13](pdf/sse-decidability-identification.pdf#page=13)

The two cut lengths may differ. A time of length u is stored at index u minus one.

[`WilliamsSSE.Paper.Cuts.cut`](Paper/CutData.lean#L36) · [`WilliamsSSE.Paper.Cuts.blocks`](Paper/CutData.lean#L39) · [`WilliamsSSE.Paper.Cuts.cut_finite`](Paper/CutData.lean#L51)

<a id="section-3"></a>

## Section 3 · The finite relative character

### [(3.1)](pdf/sse-decidability-identification.tex#L1054) · Identity · [Page 15](pdf/sse-decidability-identification.pdf#page=15)

The product and addition laws use the sign fixed in the paper.

[`WilliamsSSE.Paper.Symbols.skew`](Paper/SymbolSkew.lean#L47) · [`WilliamsSSE.Paper.Symbols.plus`](Paper/SymbolSum.lean#L23) · [`WilliamsSSE.Paper.Symbols.second`](Paper/SymbolSum.lean#L33) · [`WilliamsSSE.Paper.Symbols.first`](Paper/SymbolSkew.lean#L59)

### [(3.2)](pdf/sse-decidability-identification.tex#L1168) · Decomposition · [Page 16](pdf/sse-decidability-identification.pdf#page=16)

The relative kernel has one rotation coordinate per period above one.

[`WilliamsSSE.Paper.Layers.coordinates`](Paper/Coordinates.lean#L99) · [`WilliamsSSE.Paper.Layers.symbol_basis`](Paper/Comparison.lean#L29) · [`WilliamsSSE.Paper.Cycles.normal_form`](Paper/CyclicExpansion.lean#L34)

### [(3.3)](pdf/sse-decidability-identification.tex#L1176) · Identity · [Page 16](pdf/sse-decidability-identification.pdf#page=16)

The formula includes the case in which truncation kills the symbol.

[`WilliamsSSE.Paper.Cycles.high_symbol`](Paper/CyclicMonomial.lean#L14)

### [(3.4)](pdf/sse-decidability-identification.tex#L1281) · Identity · [Page 18](pdf/sse-decidability-identification.pdf#page=18)

The spare index is kept separate from both chosen indices.

[`WilliamsSSE.Paper.TriangleSymbol.common_first`](Paper/TriangleUnit.lean#L57) · [`WilliamsSSE.Paper.TriangleSymbol.common_last`](Paper/TriangleCommon.lean#L30) · [`WilliamsSSE.Paper.TriangleSymbol.split`](Paper/TriangleSplit.lean#L28)

### [(3.5)](pdf/sse-decidability-identification.tex#L1300) · Identity · [Page 18](pdf/sse-decidability-identification.pdf#page=18)

The inverse exists under the displayed unit hypothesis.

[`WilliamsSSE.Paper.Symbols.interchange`](Paper/SymbolInterchange.lean#L23)

### [(3.6)](pdf/sse-decidability-identification.tex#L1346) · Construction · [Page 19](pdf/sse-decidability-identification.pdf#page=19)

The matrix displayed on the left carries generator labels to the prescribed labels on the other side.

[`WilliamsSSE.Bridge.Lifts`](Solutions/Sol_WilliamsSSE_direct.lean#L70049) · [`Williams.Marks.polynomial_pair`](Solutions/Sol_WilliamsSSE_direct.lean#L55894) · [`Williams.Congruence.Character.kernel`](Solutions/Sol_WilliamsSSE_direct.lean#L54354)

### [(3.7)](pdf/sse-decidability-identification.tex#L1371) · Definition · [Page 19](pdf/sse-decidability-identification.pdf#page=19)

Removing the augmentation gives the relative class. A change of lifts with the same column classes leaves it unchanged.

[`Williams.Congruence.Character.comparison`](Solutions/Sol_WilliamsSSE_direct.lean#L54348) · [`Williams.Congruence.Character.omega`](Solutions/Sol_WilliamsSSE_direct.lean#L54351) · [`WilliamsSSE.Paper.Boundary.invariant`](Paper/BoundaryInvariant.lean#L20)

### [(3.8)](pdf/sse-decidability-identification.tex#L1399) · Identity · [Page 19](pdf/sse-decidability-identification.pdf#page=19)

The four factors are read with the two embeddings of the matrix slots.

[`Williams.Congruence.Slots.Pairing.four_display`](Solutions/Sol_WilliamsSSE_direct.lean#L54056) · [`Williams.Congruence.Slots.inverse_laws`](Solutions/Sol_WilliamsSSE_direct.lean#L54062)

### [(3.9)](pdf/sse-decidability-identification.tex#L1763) · Identity · [Page 24](pdf/sse-decidability-identification.pdf#page=24)

The sum stops when the doubled orbit length exceeds the cutoff.

[`WilliamsSSE.Paper.Cycles.exchange_charge`](Paper/CycleFormula.lean#L57) · [`WilliamsSSE.Paper.Cycles.cutoff_sum`](Paper/CycleFormula.lean#L46)

<a id="section-4"></a>

## Section 4 · Restriction to short periodic orbits

### [(4.1)](pdf/sse-decidability-identification.tex#L1857) · Construction · [Page 25](pdf/sse-decidability-identification.pdf#page=25)

Elimination updates the surviving entries. The dual sweep supplies the right factor.

[`Williams.Restriction.hit`](Solutions/Sol_WilliamsSSE_direct.lean#L48585) · [`Williams.Restriction.Roots.top`](Solutions/Sol_WilliamsSSE_direct.lean#L48600) · [`Williams.Restriction.Roots.sweep`](Solutions/Sol_WilliamsSSE_direct.lean#L48605) · [`Williams.Restriction.Cut.Closed.reorder`](Solutions/Sol_WilliamsSSE_direct.lean#L48849)

### [(4.2)](pdf/sse-decidability-identification.tex#L2074) · Definition · [Page 29](pdf/sse-decidability-identification.pdf#page=29)

The short-orbit matching is inverted when passing to the column convention. The quotient forgets the matching.

[`WilliamsSSE.Paper.Locality.delta_read`](Paper/LocalityVector.lean#L42) · [`WilliamsSSE.Paper.Forward.delta`](Paper/ForwardDelta.lean#L22) · [`WilliamsSSE.Paper.Forward.omegaClass`](Paper/ForwardDelta.lean#L25) · [`WilliamsSSE.Paper.Forward.quotient`](Paper/ForwardDelta.lean#L41) · [`WilliamsSSE.Paper.Forward.aligned`](Paper/ForwardCompanion.lean#L40)

### [(4.3)](pdf/sse-decidability-identification.tex#L2086) · Identity · [Page 29](pdf/sse-decidability-identification.pdf#page=29)

The correction has a minus sign for the forward map.

[`WilliamsSSE.Paper.Forward.change`](Paper/ForwardMixing.lean#L13) · [`WilliamsSSE.Paper.Forward.inverse`](Paper/ForwardDelta.lean#L27) · [`WilliamsSSE.Paper.Obstruction.change`](Paper/ObstructionLaws.lean#L13)

<a id="section-5"></a>

## Section 5 · Matching the return at one vertex

### [(5.1)](pdf/sse-decidability-identification.tex#L2555) · Construction · [Page 35](pdf/sse-decidability-identification.pdf#page=35)

The central vertex has one slot. The Schur complement is computed in the series ring.

[`WilliamsSSE.Marker.Pin.same`](Solutions/Sol_WilliamsSSE_direct.lean#L46808) · [`WilliamsSSE.Duration.Sheet.schur`](Solutions/Sol_WilliamsSSE_direct.lean#L62535) · [`WilliamsSSE.Duration.cut_eq`](Solutions/Sol_WilliamsSSE_direct.lean#L57001)

<a id="section-6"></a>

## Section 6 · Equal low terms and positive high terms

### [(6.1)](pdf/sse-decidability-identification.tex#L2606) · Construction · [Page 36](pdf/sse-decidability-identification.pdf#page=36)

Both presentations use the same central series and diagonal low part.

[`WilliamsSSE.Paper.Normalization.Paired`](Paper/NormalPair.lean#L27) · [`WilliamsSSE.Paper.Normalization.Presented`](Paper/NormalBoard.lean#L21) · [`WilliamsSSE.Paper.Normalization.Side.split`](Paper/NormalSide.lean#L26) · [`WilliamsSSE.Duration.split_schur`](Solutions/Sol_WilliamsSSE_direct.lean#L62631)

### [(6.2)](pdf/sse-decidability-identification.tex#L2623) · Bound · [Page 36](pdf/sse-decidability-identification.pdf#page=36)

The scale bounds apply to the regular remainder after removal of the common geometric tail.

[`WilliamsSSE.Paper.Normalization.HighPart`](Paper/NormalTail.lean#L20) · [`WilliamsSSE.Paper.Normalization.paired_analytic`](Paper/NormalFull.lean#L33) · [`WilliamsSSE.Paper.Normalization.Chosen.uniform`](Paper/NormalUniform.lean#L21)

### [(6.3)](pdf/sse-decidability-identification.tex#L2867) · Bound · [Page 40](pdf/sse-decidability-identification.pdf#page=40)

The direct high part and the entrance and exit factors are bounded separately, with row and column weights.

[`WilliamsSSE.Estimate.Pricing`](Solutions/Sol_WilliamsSSE_direct.lean#L63073) · [`WilliamsSSE.Estimate.high_form`](Solutions/Sol_WilliamsSSE_direct.lean#L63514) · [`WilliamsSSE.Estimate.Pricing.profile`](Solutions/Sol_WilliamsSSE_direct.lean#L63578)

<a id="section-7"></a>

## Section 7 · Lifting a prescribed isomorphism on the marks

### [(7.1)](pdf/sse-decidability-identification.tex#L3045) · Vanishing · [Page 42](pdf/sse-decidability-identification.pdf#page=42)

The reduced comparison is the group identity at precision K = k + k.

[`WilliamsSSE.Bridge.Protected.ready`](Solutions/Sol_WilliamsSSE_direct.lean#L73882) · [`WilliamsSSE.Bridge.Ready`](Solutions/Sol_WilliamsSSE_direct.lean#L73761) · [`WilliamsSSE.Bridge.Lifts.matched`](Solutions/Sol_WilliamsSSE_direct.lean#L70089) · [`WilliamsSSE.Bridge.Matched`](Solutions/Sol_WilliamsSSE_direct.lean#L61596)

### [(7.2)](pdf/sse-decidability-identification.tex#L3134) · Identity · [Page 43](pdf/sse-decidability-identification.pdf#page=43)

The two divisions are expressed as multiplication identities for polynomial blocks.

[`Williams.Marks.triangular`](Solutions/Sol_WilliamsSSE_direct.lean#L55641) · [`WilliamsSSE.Bridge.corrected`](Solutions/Sol_WilliamsSSE_direct.lean#L61612) · [`WilliamsSSE.Paper.Interpolation.blocks`](Paper/InterpolationBlocks.lean#L32) · [`WilliamsSSE.Paper.Interpolation.Result`](Paper/InterpolationBlocks.lean#L49)

<a id="section-8"></a>

## Section 8 · A real path with fixed determinant

### [(8.1)](pdf/sse-decidability-identification.tex#L3289) · Limit · [Page 45](pdf/sse-decidability-identification.pdf#page=45)

The coefficient limit is entrywise. The right vector uses the inverse multiplier.

[`WilliamsSSE.Paper.Interpolation.Result.curves`](Paper/InterpolationJoined.lean#L34) · [`WilliamsSSE.Paper.Interpolation.Multipliers`](Paper/InterpolationMultiply.lean#L28) · [`WilliamsSSE.Paper.Interpolation.tail`](Paper/InterpolationFactor.lean#L37) · [`WilliamsSSE.Paper.Interpolation.limit`](Paper/InterpolationLimit.lean#L45) · [`WilliamsSSE.Paper.Interpolation.real_path`](Paper/InterpolationReal.lean#L70)

### [(8.2)](pdf/sse-decidability-identification.tex#L3335) · Construction · [Page 46](pdf/sse-decidability-identification.pdf#page=46)

The determinant correction is written first as a change of one row vector.

[`Williams.Crossing.fixCost`](Solutions/Sol_WilliamsSSE_direct.lean#L40658) · [`Williams.Crossing.adjust`](Solutions/Sol_WilliamsSSE_direct.lean#L40660) · [`Williams.Crossing.adjust_diff`](Solutions/Sol_WilliamsSSE_direct.lean#L40691) · [`Williams.Crossing.fixed_det`](Solutions/Sol_WilliamsSSE_direct.lean#L40676)

### [(8.3)](pdf/sse-decidability-identification.tex#L3352) · Bound · [Page 46](pdf/sse-decidability-identification.pdf#page=46)

Under the smallness condition on the dimension times the error, the coefficient bound keeps the factor four.

[`Williams.Crossing.remDet_product`](Solutions/Sol_WilliamsSSE_direct.lean#L40385) · [`Williams.Crossing.cost_endpoint`](Solutions/Sol_WilliamsSSE_direct.lean#L40402) · [`Williams.Crossing.cost_path`](Solutions/Sol_WilliamsSSE_direct.lean#L40467) · [`Williams.Crossing.exact_cost`](Solutions/Sol_WilliamsSSE_direct.lean#L40476)

### [(8.4)](pdf/sse-decidability-identification.tex#L3406) · Identity · [Page 47](pdf/sse-decidability-identification.pdf#page=47)

Multiplying the inverse by the divisor at the inner pole gives a continuous family.

[`Williams.Crossing.killed_inverse`](Solutions/Sol_WilliamsSSE_direct.lean#L39619) · [`Williams.Crossing.OnePole.formula`](Solutions/Sol_WilliamsSSE_direct.lean#L39775) · [`Williams.Crossing.OnePole.back`](Solutions/Sol_WilliamsSSE_direct.lean#L39798)

### [(8.5)](pdf/sse-decidability-identification.tex#L3429) · Construction · [Page 47](pdf/sse-decidability-identification.pdf#page=47)

The lift satisfies both the column at the outer point and the scaled row at the inner point.

[`Williams.Transport.two_point`](Solutions/Sol_WilliamsSSE_direct.lean#L38598) · [`Williams.Transport.Lift.col`](Solutions/Sol_WilliamsSSE_direct.lean#L38593) · [`Williams.Transport.Lift.row`](Solutions/Sol_WilliamsSSE_direct.lean#L38594)

<a id="section-9"></a>

## Section 9 · Integral approximation with an exact endpoint

### [(9.1)](pdf/sse-decidability-identification.tex#L3554) · Bound · [Page 49](pdf/sse-decidability-identification.pdf#page=49)

Lean retains a finite bound in terms of the numerical scale and the depth.

[`Williams.Rounding.Slack`](Solutions/Sol_WilliamsSSE_direct.lean#L32206) · [`Williams.Rounding.continuous_tracking`](Solutions/Sol_WilliamsSSE_direct.lean#L33999) · [`Williams.Rounding.integral_tracking`](Solutions/Sol_WilliamsSSE_direct.lean#L34207) · [`WilliamsSSE.Paper.Tracking.overhead`](Paper/TrackingRate.lean#L38)

### [(9.2)](pdf/sse-decidability-identification.tex#L3688) · Identity · [Page 51](pdf/sse-decidability-identification.pdf#page=51)

The inverse of the diagonal entry is supplied with a multiplication identity.

[`Williams.Rounding.two`](Solutions/Sol_WilliamsSSE_direct.lean#L30066) · [`Williams.Rounding.four`](Solutions/Sol_WilliamsSSE_direct.lean#L30070) · [`Williams.Rounding.two_word`](Solutions/Sol_WilliamsSSE_direct.lean#L30115)

### [(9.3)](pdf/sse-decidability-identification.tex#L3712) · Identity · [Page 51](pdf/sse-decidability-identification.pdf#page=51)

Two four-factor block products implement the stabilized commutator.

[`Williams.Rounding.Eight`](Solutions/Sol_WilliamsSSE_direct.lean#L32554) · [`Williams.Rounding.eight`](Solutions/Sol_WilliamsSSE_direct.lean#L32562) · [`Williams.Rounding.ByParts.four`](Solutions/Sol_WilliamsSSE_direct.lean#L35358)

<a id="section-10"></a>

## Section 10 · From integral paths to positive words

### [(10.1)](pdf/sse-decidability-identification.tex#L3853) · Bound · [Page 53](pdf/sse-decidability-identification.pdf#page=53)

The two errors are measured after multiplying on opposite sides by the inverse path or the path.

[`Williams.Rounding.ClosePair`](Solutions/Sol_WilliamsSSE_direct.lean#L34111) · [`Williams.Rounding.Coupled`](Solutions/Sol_WilliamsSSE_direct.lean#L34125) · [`Williams.Rounding.integral_tracking`](Solutions/Sol_WilliamsSSE_direct.lean#L34207)

### [(10.2)](pdf/sse-decidability-identification.tex#L3902) · Bound · [Page 54](pdf/sse-decidability-identification.pdf#page=54)

The numerical window reserves enough of the low coefficient to pay the disturbance.

[`Williams.Rounding.room`](Solutions/Sol_WilliamsSSE_direct.lean#L34595) · [`Williams.Rounding.Tuning.reach`](Solutions/Sol_WilliamsSSE_direct.lean#L34816) · [`Williams.Crossing.Window.reach`](Solutions/Sol_WilliamsSSE_direct.lean#L41961) · [`Williams.Crossing.Window.calibrated`](Solutions/Sol_WilliamsSSE_direct.lean#L42025)

### [(10.3)](pdf/sse-decidability-identification.tex#L3959) · Identity · [Page 55](pdf/sse-decidability-identification.pdf#page=55)

The doubled off-diagonal blocks carry one delay. The lower diagonal has an extra double delay.

[`Williams.Rounding.copy`](Solutions/Sol_WilliamsSSE_direct.lean#L35467) · [`Williams.Rounding.copy_return`](Solutions/Sol_WilliamsSSE_direct.lean#L35585) · [`Williams.Rounding.Safe.doubled`](Solutions/Sol_WilliamsSSE_direct.lean#L35701)

### [(10.4)](pdf/sse-decidability-identification.tex#L4079) · Representation · [Page 56](pdf/sse-decidability-identification.pdf#page=56)

The finite-chart series describe the general central matrix. The positivity construction uses the one-hub presentation.

[`WilliamsSSE.Paper.Cuts.FiniteChart.entrance_series`](Paper/ChartExpansion.lean#L16) · [`WilliamsSSE.Paper.Cuts.FiniteChart.exit_series`](Paper/ChartExpansion.lean#L20) · [`Williams.Rounding.Hub.in_return`](Solutions/Sol_WilliamsSSE_direct.lean#L36949) · [`Williams.Rounding.Hub.out_return`](Solutions/Sol_WilliamsSSE_direct.lean#L36954) · [`Williams.Rounding.Hub.FiniteData.finite_cut`](Solutions/Sol_WilliamsSSE_direct.lean#L36965)

### [(10.5)](pdf/sse-decidability-identification.tex#L4144) · Hypotheses · [Page 57](pdf/sse-decidability-identification.pdf#page=57)

Depth is half the cutoff. The bounds on the two radii enter with the pole data.

[`Williams.Crossing.Window`](Solutions/Sol_WilliamsSSE_direct.lean#L41786) · [`Williams.Crossing.Window.margins`](Solutions/Sol_WilliamsSSE_direct.lean#L41861) · [`Williams.Crossing.Window.calibrated`](Solutions/Sol_WilliamsSSE_direct.lean#L42025)

<a id="section-11"></a>

## Section 11 · Returning to original time and joining components

### [(11.1)](pdf/sse-decidability-identification.tex#L4374) · Factorization · [Page 60](pdf/sse-decidability-identification.pdf#page=60)

The two products give the displayed replacement for a transient block. The recurrence reduction also works before any reordering.

[`WilliamsSSE.Paper.BlockCuts.first`](Paper/BlockTransient.lean#L26) · [`WilliamsSSE.Paper.BlockCuts.second`](Paper/BlockTransient.lean#L37) · [`WilliamsSSE.Paper.BlockCuts.remove`](Paper/BlockTransient.lean#L42) · [`Williams.Components.delete_one`](Solutions/Sol_WilliamsSSE_direct.lean#L8769) · [`Williams.Components.recurrent_model`](Solutions/Sol_WilliamsSSE_direct.lean#L8850)

### [(11.2)](pdf/sse-decidability-identification.tex#L4405) · Definition · [Page 61](pdf/sse-decidability-identification.pdf#page=61)

The two factorizations use the same lag. The second intertwining identity is written in reverse order.

[`Williams.Components.Lag`](Solutions/Sol_WilliamsSSE_direct.lean#L5492) · [`Williams.PositiveDelay.lag_iff`](Solutions/Sol_WilliamsSSE_direct.lean#L12125)

### [(11.3)](pdf/sse-decidability-identification.tex#L4531) · Factorization · [Page 62](pdf/sse-decidability-identification.pdf#page=62)

The order of the forward and reverse products distinguishes the two cuts.

[`WilliamsSSE.Paper.BlockCuts.prefix_pair`](Paper/BlockFactors.lean#L14) · [`WilliamsSSE.Paper.BlockCuts.suffix_pair`](Paper/BlockFactors.lean#L19) · [`Williams.Components.Cut.cut_eq`](Solutions/Sol_WilliamsSSE_direct.lean#L5960) · [`Williams.Components.Cut.cut_through`](Solutions/Sol_WilliamsSSE_direct.lean#L5989)

### [(11.4)](pdf/sse-decidability-identification.tex#L4660) · Factorization · [Page 64](pdf/sse-decidability-identification.pdf#page=64)

The forward rectangles form a word on the diagonal. Its reverse word gives the common lag and the intertwiner.

[`Williams.Components.word_diagonal`](Solutions/Sol_WilliamsSSE_direct.lean#L5483) · [`Williams.Components.reverse_word`](Solutions/Sol_WilliamsSSE_direct.lean#L5456) · [`Williams.Action.Word.comm`](Solutions/Sol_WilliamsSSE_direct.lean#L4144)

### [(11.5)](pdf/sse-decidability-identification.tex#L4675) · Factorization · [Page 64](pdf/sse-decidability-identification.pdf#page=64)

Both powers are retained. The auxiliary exponent is the sum of the reversal lag, a stabilization index and an extra delay.

[`Williams.Components.Cut.two_factors`](Solutions/Sol_WilliamsSSE_direct.lean#L6624) · [`Williams.Components.Cut.lag_run`](Solutions/Sol_WilliamsSSE_direct.lean#L6069) · [`Williams.Components.prepared_product`](Solutions/Sol_WilliamsSSE_direct.lean#L7200)

### [(11.6)](pdf/sse-decidability-identification.tex#L4703) · Identity · [Page 65](pdf/sse-decidability-identification.pdf#page=65)

The residual is written as the identity plus a strictly upper block matrix.

[`Williams.Components.transport`](Solutions/Sol_WilliamsSSE_direct.lean#L5548) · [`Williams.Components.deep_cuts`](Solutions/Sol_WilliamsSSE_direct.lean#L5561) · [`Williams.Components.residual_eq`](Solutions/Sol_WilliamsSSE_direct.lean#L5527)

### [(11.7)](pdf/sse-decidability-identification.tex#L4749) · Identity · [Page 65](pdf/sse-decidability-identification.pdf#page=65)

The two sums agree after adding the diagonal terms to opposite sides, an identity over the naturals.

[`Williams.Components.start_eq`](Solutions/Sol_WilliamsSSE_direct.lean#L4960) · [`Williams.Components.finish_eq`](Solutions/Sol_WilliamsSSE_direct.lean#L4966) · [`Williams.Components.balance`](Solutions/Sol_WilliamsSSE_direct.lean#L4972) · [`Williams.Components.initial_entry`](Solutions/Sol_WilliamsSSE_direct.lean#L4841)

### [(11.8)](pdf/sse-decidability-identification.tex#L4757) · Bound · [Page 66](pdf/sse-decidability-identification.pdf#page=66)

The lower bound on a later column pays for one step before its new contribution is added.

[`Williams.Components.guard_later`](Solutions/Sol_WilliamsSSE_direct.lean#L4615) · [`Williams.Components.guard_all`](Solutions/Sol_WilliamsSSE_direct.lean#L4631) · [`Williams.Components.pay_block`](Solutions/Sol_WilliamsSSE_direct.lean#L4672)

<a id="section-12"></a>

## Section 12 · Selecting all component actions simultaneously

### [(12.1)](pdf/sse-decidability-identification.tex#L4867) · Representation · [Page 67](pdf/sse-decidability-identification.pdf#page=67)

Both rational representatives can be cleared for all sufficiently large delays.

[`WilliamsSSE.Paper.Clearing.Reads`](Paper/ClearingActions.lean#L18) · [`WilliamsSSE.Paper.Clearing.Iso.clears`](Paper/ClearingPairs.lean#L31)

### [(12.2)](pdf/sse-decidability-identification.tex#L4927) · Bound · [Page 68](pdf/sse-decidability-identification.pdf#page=68)

The two entrywise tests are proved for the weighted diagonal blocks.

[`Williams.PositiveDelay.weighted_tests`](Solutions/Sol_WilliamsSSE_direct.lean#L10110) · [`Williams.PositiveDelay.weight_left`](Solutions/Sol_WilliamsSSE_direct.lean#L10086) · [`Williams.PositiveDelay.weight_right`](Solutions/Sol_WilliamsSSE_direct.lean#L10097)

### [(12.3)](pdf/sse-decidability-identification.tex#L4945) · Bound · [Page 68](pdf/sse-decidability-identification.pdf#page=68)

The first term and the right-hand multiple retain the factor n + 1.

[`Williams.PositiveDelay.weighted_sum`](Solutions/Sol_WilliamsSSE_direct.lean#L9876) · [`Williams.PositiveDelay.weighted_delay`](Solutions/Sol_WilliamsSSE_direct.lean#L9903)

### [(12.4)](pdf/sse-decidability-identification.tex#L5037) · Equivalence · [Page 69](pdf/sse-decidability-identification.pdf#page=69)

Mutual corner inverses induce the isomorphism between the two summands of the localized order.

[`WilliamsSSE.Paper.Corner.Pair`](Paper/CornerPairs.lean#L13) · [`WilliamsSSE.Paper.OrderLocalization.ofPair`](Paper/OrderCorrespondence.lean#L12) · [`WilliamsSSE.Paper.OrderLocalization.corresponds`](Paper/OrderCorrespondence.lean#L41)

### [(12.5)](pdf/sse-decidability-identification.tex#L5353) · Identity · [Page 74](pdf/sse-decidability-identification.pdf#page=74)

Each primary determinant is read on its chosen representative. The value is independent of the stationary lattice.

[`WilliamsSSE.Paper.LatticeCharacter.xi_read`](Paper/XiIntegral.lean#L47) · [`WilliamsSSE.Paper.LatticeCharacter.determinant_formula`](Paper/FieldRepresentatives.lean#L31) · [`WilliamsSSE.Paper.LatticeCharacter.stationary_determinant`](Paper/FieldTheorem.lean#L15)

<a id="section-15"></a>

## Section 15 · Counting the strong classes inside a shift equivalence class

### [(15.1)](pdf/sse-decidability-identification.tex#L5868) · Identity · [Page 81](pdf/sse-decidability-identification.pdf#page=81)

The group index is the cardinality of the fibre in the primitive case.

[`WilliamsSSE.Paper.Named.intrinsic_index`](Paper/NamedIntrinsic.lean#L30) · [`WilliamsSSE.Paper.Named.orderedImage_iff`](Paper/NamedIntrinsic.lean#L18)

### [(15.2)](pdf/sse-decidability-identification.tex#L6080) · Identity · [Page 84](pdf/sse-decidability-identification.pdf#page=84)

Matching a component reindexes its coordinate and identifies the two quotients by their equal periodic subgroups.

[`WilliamsSSE.Paper.AffineLabels.regraded_mul`](Paper/AffineCells.lean#L22) · [`WilliamsSSE.SG.WordCost.add`](Solutions/Sol_WilliamsSSE_direct.lean#L20891) · [`WilliamsSSE.SG.same_group`](Solutions/Sol_WilliamsSSE_direct.lean#L20884) · [`WilliamsSSE.Paper.ReturnLabels.pull_at`](Paper/ReturnFamily.lean#L47) · [`WilliamsSSE.Paper.ReturnLabels.cocycle`](Paper/ReturnAffine.lean#L20) · [`WilliamsSSE.Paper.ReturnLabels.translate_comp`](Paper/ReturnAffine.lean#L36)

<a id="section-16"></a>

## Section 16 · An exact factorial example

### [(16.1)](pdf/sse-decidability-identification.tex#L6230) · Identity · [Page 86](pdf/sse-decidability-identification.pdf#page=86)

The class count divides the product over missing least periods. The list stops at a certified period cutoff.

[`WilliamsSSE.Paper.SplitIndex.formula`](Paper/IndexFormula.lean#L28) · [`WilliamsSSE.Paper.SplitIndex.classes_divide`](Paper/IndexDivisor.lean#L43) · [`WilliamsSSE.Paper.SplitIndex.computed_product`](Paper/IndexComputed.lean#L52) · [`WilliamsSSE.Paper.SplitIndex.introduction`](Paper/IndexPerron.lean#L29)

### [(16.2)](pdf/sse-decidability-identification.tex#L6655) · Identity · [Page 91](pdf/sse-decidability-identification.pdf#page=91)

The factors use the same multiplier before reduction. The formula allows repeated factors with their indices.

[`WilliamsSSE.Paper.Theta.relative_product`](Paper/ThetaFactorization.lean#L17) · [`WilliamsSSE.Paper.Theta.product`](Paper/ThetaFactorization.lean#L32) · [`WilliamsSSE.Paper.Theta.product_sum`](Paper/ThetaMany.lean#L26)

<a id="section-17"></a>

## Section 17 · An explicit lattice algorithm

### [(17.1)](pdf/sse-decidability-identification.tex#L6870) · Bound · [Page 94](pdf/sse-decidability-identification.pdf#page=94)

The coordinate bound is uniform over nonzero coordinates and includes empty index sets.

[`WilliamsSSE.Lattice.gap`](Solutions/Sol_WilliamsSSE_direct.lean#L2002) · [`WilliamsSSE.Order.amp`](Solutions/Sol_WilliamsSSE_direct.lean#L22173) · [`WilliamsSSE.Lattice.coordinate`](Solutions/Sol_WilliamsSSE_direct.lean#L1728) · [`WilliamsSSE.Order.coordinates`](Solutions/Sol_WilliamsSSE_direct.lean#L22182)

### [(17.2)](pdf/sse-decidability-identification.tex#L6902) · Bound · [Page 95](pdf/sse-decidability-identification.pdf#page=95)

The averaging bound uses the integral trace estimate with the size of the order and the module dimension kept separate.

[`WilliamsSSE.Lattice.projection`](Solutions/Sol_WilliamsSSE_direct.lean#L565) · [`WilliamsSSE.Paper.Forms.work`](Paper/FormsOrder.lean#L31) · [`WilliamsSSE.Paper.Forms.bound`](Paper/FormsOrder.lean#L32) · [`WilliamsSSE.Paper.Forms.dual_cap`](Paper/FormsTrace.lean#L52) · [`WilliamsSSE.Paper.Forms.limit`](Paper/FormsThreshold.lean#L21) · [`WilliamsSSE.Paper.Forms.order_splits`](Paper/FormsThreshold.lean#L36)

### [(17.3)](pdf/sse-decidability-identification.tex#L7024) · Bound · [Page 97](pdf/sse-decidability-identification.pdf#page=97)

The power of 8M is computed as its square raised to the rank.

[`WilliamsSSE.Paper.Forms.height`](Paper/FormsRadius.lean#L17) · [`WilliamsSSE.Paper.Forms.sizeCap`](Paper/FormsRadius.lean#L18) · [`WilliamsSSE.Paper.Forms.cap`](Paper/FormsBounds.lean#L19) · [`WilliamsSSE.Paper.Forms.transition`](Paper/FormsRadius.lean#L19) · [`WilliamsSSE.Paper.Forms.exact_transition`](Paper/FormsRadius.lean#L47)

<a id="section-18"></a>

## Section 18 · An alternative test by sign-gyration

### [(18.1)](pdf/sse-decidability-identification.tex#L7121) · Identity · [Page 98](pdf/sse-decidability-identification.pdf#page=98)

Coordinate j of the printed vector uses index j minus one. The half turn is multiplied by the sum of inversion parities at the indicated divisors.

[`WilliamsSSE.Paper.SignGyration.signAt`](Paper/GyrationParity.lean#L38) · [`WilliamsSSE.Paper.SignGyration.late`](Paper/GyrationSeries.lean#L41) · [`WilliamsSSE.Paper.SignGyration.formula`](Paper/GyrationCoordinates.lean#L32) · [`WilliamsSSE.Paper.SignGyration.odd`](Paper/GyrationCoordinates.lean#L41) · [`WilliamsSSE.Periods.Plan.value_comp`](Solutions/Sol_WilliamsSSE_direct.lean#L20025) · [`WilliamsSSE.Paper.SignGyration.composition`](Paper/GyrationPaths.lean#L24) · [`WilliamsSSE.Paper.SignGyration.actual`](Paper/GyrationPaths.lean#L34)

### [(18.2)](pdf/sse-decidability-identification.tex#L7136) · Definition · [Page 98](pdf/sse-decidability-identification.pdf#page=98)

The modulus is the product over prime factors with the stated extra base-p logarithm. The congruence is coordinatewise.

[`WilliamsSSE.Paper.Sharp.period`](Paper/SharpBinomial.lean#L17) · [`WilliamsSSE.Paper.Sharp.sufficient`](Paper/SharpBinomial.lean#L35) · [`WilliamsSSE.Paper.Sharp.sgmod`](Paper/SharpRule.lean#L47) · [`WilliamsSSE.Paper.Sharp.nonnegative`](Paper/SharpRule.lean#L53)

### [(18.3)](pdf/sse-decidability-identification.tex#L7254) · Identity · [Page 100](pdf/sse-decidability-identification.pdf#page=100)

The positive identity is transported to the signed cost by the matrix rule.

[`WilliamsSSE.PositiveRule.Triangle`](Solutions/Sol_WilliamsSSE_direct.lean#L16660) · [`WilliamsSSE.SG.triangle`](Solutions/Sol_WilliamsSSE_direct.lean#L19811) · [`WilliamsSSE.SG.natural`](Solutions/Sol_WilliamsSSE_direct.lean#L19833) · [`WilliamsSSE.SG.rule`](Solutions/Sol_WilliamsSSE_direct.lean#L19831) · [`Williams.StationaryTriangles.MatrixRule.triangle`](Solutions/Sol_WilliamsSSE_direct.lean#L2926)

### [(18.4)](pdf/sse-decidability-identification.tex#L7389) · Identity · [Page 102](pdf/sse-decidability-identification.pdf#page=102)

The auxiliary root index is distinct from the two original indices. The product of the three entries vanishes.

[`Williams.Layer.opp_product`](Solutions/Sol_WilliamsSSE_direct.lean#L68450) · [`Williams.Layer.opp_move`](Solutions/Sol_WilliamsSSE_direct.lean#L68465)

### [(18.5)](pdf/sse-decidability-identification.tex#L7418) · Identity · [Page 102](pdf/sse-decidability-identification.pdf#page=102)

The constant conjugation identity holds for every square-zero parameter, including its negative.

[`Williams.Layer.const_opp`](Solutions/Sol_WilliamsSSE_direct.lean#L68662) · [`Williams.Layer.conj_op_minus`](Solutions/Sol_WilliamsSSE_direct.lean#L68954) · [`Williams.Layer.conj_op_plus`](Solutions/Sol_WilliamsSSE_direct.lean#L68960)

### [(18.6)](pdf/sse-decidability-identification.tex#L7572) · Identity · [Page 104](pdf/sse-decidability-identification.pdf#page=104)

For the prescribed map the word cost is subtracted from the sign-gyration vector.

[`WilliamsSSE.Paper.Transport.sg_comparison`](Paper/TransportDelta.lean#L80) · [`WilliamsSSE.Paper.Transport.Recorded.intrinsic`](Paper/TransportTelescope.lean#L75) · [`WilliamsSSE.Paper.Forward.comparison_path`](Paper/ForwardPrescribed.lean#L20)

### [(18.7)](pdf/sse-decidability-identification.tex#L7598) · Construction · [Page 104](pdf/sse-decidability-identification.pdf#page=104)

The pivot list fixes the elimination order. The spare index carries the compensating diagonal entry.

[`WilliamsSSE.Paper.SchurLift.left`](Paper/SchurOrdered.lean#L14) · [`WilliamsSSE.Paper.SchurLift.right`](Paper/SchurOrdered.lean#L17) · [`WilliamsSSE.Paper.SchurLift.eliminate`](Paper/SchurOrdered.lean#L20) · [`WilliamsSSE.Paper.SchurLift.diagWord`](Paper/SchurOrdered.lean#L23) · [`WilliamsSSE.Paper.SchurLift.lift`](Paper/SchurOrdered.lean#L26) · [`WilliamsSSE.Paper.SchurLift.normalizer`](Paper/SchurNormal.lean#L23)

### [(18.8)](pdf/sse-decidability-identification.tex#L7708) · Identity · [Page 106](pdf/sse-decidability-identification.pdf#page=106)

There are two boundary terms, one for the row calculation and one for the column calculation.

[`WilliamsSSE.Delay.row_relation`](Solutions/Sol_WilliamsSSE_direct.lean#L67641) · [`WilliamsSSE.Delay.col_relation`](Solutions/Sol_WilliamsSSE_direct.lean#L67778) · [`WilliamsSSE.Delay.row_change`](Solutions/Sol_WilliamsSSE_direct.lean#L67840) · [`WilliamsSSE.Delay.col_change`](Solutions/Sol_WilliamsSSE_direct.lean#L67854) · [`WilliamsSSE.Delay.nil`](Solutions/Sol_WilliamsSSE_direct.lean#L67954)

<a id="section-19"></a>

## Section 19 · Evaluation by successive pivots

### [(19.1)](pdf/sse-decidability-identification.tex#L8502) · Identity · [Page 116](pdf/sse-decidability-identification.pdf#page=116)

The ordered interchange uses the sign for the new order relative to the old one.

[`WilliamsSSE.Paper.Scan.crossing`](Paper/ScanSymbol.lean#L45) · [`WilliamsSSE.Paper.TriangleSymbol.exact_crossing`](Paper/TriangleCrossing.lean#L16) · [`WilliamsSSE.Paper.SchurLift.price_formula`](Paper/SchurConcrete.lean#L66)

### [(19.2)](pdf/sse-decidability-identification.tex#L8512) · Identity · [Page 116](pdf/sse-decidability-identification.pdf#page=116)

The third index is the common spare for the two diagonal factors.

[`WilliamsSSE.Paper.TriangleSymbol.split`](Paper/TriangleSplit.lean#L28)

### [(19.3)](pdf/sse-decidability-identification.tex#L8558) · Expansion · [Page 117](pdf/sse-decidability-identification.pdf#page=117)

The Euler exponents are uniquely determined by the pivot units through the truncation degree.

[`WilliamsSSE.Paper.Euler.euler`](Paper/EulerUnits.lean#L55) · [`WilliamsSSE.Paper.Euler.coord`](Paper/EulerUnique.lean#L57) · [`WilliamsSSE.Paper.Transport.Blueprint.euler`](Paper/TransportExponents.lean#L53)

### [(19.4)](pdf/sse-decidability-identification.tex#L8570) · Definition · [Page 117](pdf/sse-decidability-identification.pdf#page=117)

The ordering costs are summed over pairs of distinct rows with reversed degrees.

[`WilliamsSSE.Paper.Transport.pairSum`](Paper/TransportBlocks.lean#L62) · [`WilliamsSSE.Paper.Transport.crossingSum`](Paper/TransportPairs.lean#L42) · [`WilliamsSSE.Paper.Sorting.vertexCost`](Paper/TorusBlocks.lean#L15) · [`WilliamsSSE.Paper.Sorting.endpoint`](Paper/TorusRead.lean#L48) · [`WilliamsSSE.Paper.Transport.endpoint`](Paper/TransportEvaluation.lean#L63)

### [(19.5)](pdf/sse-decidability-identification.tex#L8669) · Identity · [Page 119](pdf/sse-decidability-identification.pdf#page=119)

Endpoint costs occur in source-minus-target order. The unquotiented formula also retains the chosen periodic matching.

[`WilliamsSSE.Paper.Transport.evaluation`](Paper/TransportEvaluation.lean#L71) · [`WilliamsSSE.Paper.Forward.pivot`](Paper/ForwardPivot.lean#L26) · [`WilliamsSSE.Paper.Forward.pivot_exact`](Paper/ForwardPivot.lean#L42)

### [(19.6)](pdf/sse-decidability-identification.tex#L8734) · Identity · [Page 120](pdf/sse-decidability-identification.pdf#page=120)

The number multiplying the Euler vector is the exponent of the monomial, stored as an index plus one.

[`WilliamsSSE.Paper.Euler.phi_formula`](Paper/EulerDigits.lean#L16) · [`WilliamsSSE.Paper.Euler.phi_monomial`](Paper/EulerDivide.lean#L47) · [`WilliamsSSE.Paper.Euler.symbol_basis`](Paper/EulerDigits.lean#L32)

### [(19.7)](pdf/sse-decidability-identification.tex#L8753) · Identity · [Page 120](pdf/sse-decidability-identification.pdf#page=120)

Solving the triangular system gives the needed coordinates. The summation carries a minus sign.

[`WilliamsSSE.Paper.Euler.system`](Paper/EulerColumns.lean#L27) · [`WilliamsSSE.Paper.Euler.system_unique`](Paper/EulerColumns.lean#L50) · [`WilliamsSSE.Paper.Euler.value`](Paper/EulerDigits.lean#L39) · [`WilliamsSSE.Paper.Euler.formula`](Paper/EulerDigits.lean#L43)

### [(19.8)](pdf/sse-decidability-identification.tex#L8821) · Criterion · [Page 121](pdf/sse-decidability-identification.pdf#page=121)

Lean uses j + 1 for the terminal degree. The final digit is required to vanish for all multiples of the proposed modulus.

[`WilliamsSSE.Paper.Residues.Terminal`](Paper/ResidueTest.lean#L13) · [`WilliamsSSE.Paper.Residues.Uniform.terminal`](Paper/ResidueTest.lean#L16) · [`WilliamsSSE.Paper.Scan.StableAt.terminal`](Paper/ScanExact.lean#L17) · [`WilliamsSSE.Paper.Residues.exact_modulus`](Paper/ResidueExact.lean#L37) · [`WilliamsSSE.Paper.Scan.exact_modulus`](Paper/ScanExact.lean#L35)

<a id="section-20"></a>

## Section 20 · The cost of testing a given action

### [(20.1)](pdf/sse-decidability-identification.tex#L9304) · Equivalence · [Page 128](pdf/sse-decidability-identification.pdf#page=128)

The right side includes invertibility even when the tested rational is an endpoint. The Boolean test uses integer determinants.

[`WilliamsSSE.Paper.PerronTest.inverse_iff`](Paper/PerronResolvent.lean#L21) · [`WilliamsSSE.Paper.PerronTest.test_inverse`](Paper/PerronResolvent.lean#L29) · [`WilliamsSSE.Paper.PerronTest.cramer_rule`](Paper/PerronCompare.lean#L13)

### [(20.2)](pdf/sse-decidability-identification.tex#L9469) · Identity · [Page 130](pdf/sse-decidability-identification.pdf#page=130)

The maximum label already stabilizes by the dimension of the source matrix.

[`WilliamsSSE.Paper.Prescription.early_label`](Paper/PrescribeSignedLabels.lean#L35) · [`WilliamsSSE.Paper.Prescription.full_label`](Paper/PrescribeSignedLabels.lean#L27) · [`WilliamsSSE.Paper.Prescription.label_decreases`](Paper/PrescribeSignedLabels.lean#L17)

### [(20.3)](pdf/sse-decidability-identification.tex#L9593) · Equivalence · [Page 132](pdf/sse-decidability-identification.pdf#page=132)

A rising scalar may have an infinite positive limit. Eventual vanishing is checked separately.

[`WilliamsSSE.Paper.Orbit.phase_limit`](Paper/OrbitPhaseLimit.lean#L16) · [`WilliamsSSE.Paper.Orbit.Rising.positive_iff`](Paper/OrbitDiverges.lean#L30) · [`WilliamsSSE.Paper.Orbit.zero_criterion`](Paper/OrbitZero.lean#L17)

### [(20.4)](pdf/sse-decidability-identification.tex#L9667) · Limit · [Page 133](pdf/sse-decidability-identification.pdf#page=133)

The complex recurrence formula gives the real limit after testing convergence.

[`WilliamsSSE.Paper.Orbit.value`](Paper/OrbitConstant.lean#L23) · [`WilliamsSSE.Paper.Orbit.corrected_limit`](Paper/OrbitConstant.lean#L61) · [`WilliamsSSE.Paper.Orbit.limit_real`](Paper/OrbitRealValue.lean#L18) · [`WilliamsSSE.Paper.Orbit.finite_limit`](Paper/OrbitLimit.lean#L25)

### [(20.5)](pdf/sse-decidability-identification.tex#L9822) · Bound · [Page 135](pdf/sse-decidability-identification.pdf#page=135)

The estimate retains the factor one half in front of the finite mass of the differences.

[`WilliamsSSE.Paper.Orbit.Controlled.past`](Paper/OrbitPast.lean#L37) · [`WilliamsSSE.Paper.Orbit.spacings`](Paper/OrbitPast.lean#L20) · [`WilliamsSSE.Paper.Orbit.spacing_bound`](Paper/OrbitPast.lean#L22)

### [(20.6)](pdf/sse-decidability-identification.tex#L10059) · Relation · [Page 138](pdf/sse-decidability-identification.pdf#page=138)

The strip balances the two products on the interior levels and separates the two endpoint contributions.

[`WilliamsSSE.Paper.Strip.Diagram.balance`](Paper/StripShape.lean#L27) · [`WilliamsSSE.Paper.Strip.Diagram.front`](Paper/StripShape.lean#L33) · [`WilliamsSSE.Paper.Strip.Diagram.rear`](Paper/StripShape.lean#L34) · [`WilliamsSSE.Paper.Strip.Diagram.products`](Paper/StripSegment.lean#L55)

### [(20.7)](pdf/sse-decidability-identification.tex#L10281) · Identity · [Page 141](pdf/sse-decidability-identification.pdf#page=141)

Clearing the denominator multiplies the power of the target matrix by the scalar.

[`WilliamsSSE.Paper.Words.Delay.At.recovers`](Paper/DelayStable.lean#L36) · [`WilliamsSSE.Paper.Words.Delay.At.inverse`](Paper/DelayStable.lean#L43) · [`WilliamsSSE.Paper.Words.Delay.At.evaluate`](Paper/DelayStable.lean#L54)

<a id="section-21"></a>

## Section 21 · Space for the unrestricted decision

### [(21.1)](pdf/sse-decidability-identification.tex#L10573) · Criterion · [Page 145](pdf/sse-decidability-identification.pdf#page=145)

The direct relation includes the two possible denominators, bounds on both matrices and divisibility of the inverse product.

[`WilliamsSSE.Paper.Local.Direct`](Paper/LocalDirect.lean#L26) · [`WilliamsSSE.Paper.Local.test_iff`](Paper/LocalTest.lean#L24) · [`WilliamsSSE.Paper.Local.Direct.iso`](Paper/LocalDirect.lean#L48)

<a id="section-22"></a>

## Section 22 · An SSE-based zero-knowledge identification

### [(22.1)](pdf/sse-decidability-identification.tex#L12115) · Definition · [Page 167](pdf/sse-decidability-identification.pdf#page=167)

The same fixed-width factors yield the checked certificate in their original order.

[`SSEID.Chain`](SSEID.lean#L256) · [`SSEID.Protocol.statement`](Paper/Residual.lean#L20) · [`SSEID.Circuit.Encoding.chain_iff`](Paper/FactorLinks.lean#L40) · [`SSEID.Circuit.Encoding.checked_bits`](Paper/FactorCertificate.lean#L31) · [`SSEID.Circuit.Encoding.certificate_length`](Paper/FactorCertificate.lean#L27)

### [(22.2)](pdf/sse-decidability-identification.tex#L12155) · Assumption · [Page 167](pdf/sse-decidability-identification.pdf#page=167)

This is the security premise on the exact enrollment distribution. Negligible success is an explicit hypothesis.

[`SSEID.Circuit.validWidth`](Paper/SearchHypothesis.lean#L19) · [`SSEID.Circuit.issued`](Paper/SearchHypothesis.lean#L21) · [`SSEID.Circuit.HardSSE`](Paper/SearchHypothesis.lean#L27)

### [(22.3)](pdf/sse-decidability-identification.tex#L12265) · Bound · [Page 169](pdf/sse-decidability-identification.pdf#page=169)

The error bound is strict. The two vector bounds are non-strict.

[`SSEID.Enrollment.errLimit`](Paper/Bounds.lean#L25) · [`SSEID.Enrollment.vecLimit`](Paper/Bounds.lean#L24) · [`SSEID.Enrollment.Bounded`](Paper/Bounds.lean#L27) · [`SSEID.Enrollment.Bounded.update`](Paper/Bounds.lean#L123) · [`SSEID.Enrollment.Bounded.factors`](Paper/Bounds.lean#L166)

### [(22.4)](pdf/sse-decidability-identification.tex#L12386) · Bound · [Page 171](pdf/sse-decidability-identification.pdf#page=171)

The parameter Q in the paper is a power of two. The reduction retains the factor eight.

[`SSEID.Hill.eligible_gap`](Paper/ConditionalBit.lean#L18) · [`SSEID.Hill.conditional_bit`](Paper/ConditionalBit.lean#L73)

### [(22.5)](pdf/sse-decidability-identification.tex#L12517) · Bound · [Page 173](pdf/sse-decidability-identification.pdf#page=173)

The loss contains the per-block contribution and one additional slack term.

[`SSEID.Hill.loss`](Paper/BlockSecurity.lean#L45) · [`SSEID.Hill.block_security`](Paper/BlockSecurity.lean#L48) · [`SSEID.Hill.poly_reduction`](Paper/ReductionCost.lean#L52)

### [(22.6)](pdf/sse-decidability-identification.tex#L12583) · Definition · [Page 174](pdf/sse-decidability-identification.pdf#page=174)

Bit equations and all matrix-product equations are checked together over the residue ring.

[`SSEID.residual`](SSEID.lean#L207) · [`SSEID.Protocol.F`](Paper/Residual.lean#L23) · [`SSEID.Protocol.quadratic`](Paper/Residual.lean#L26) · [`SSEID.Protocol.zeros`](Paper/Residual.lean#L30)

### [(22.7)](pdf/sse-decidability-identification.tex#L12598) · Identity · [Page 174](pdf/sse-decidability-identification.pdf#page=174)

The three local outputs sum to the full residual. Adjacent views determine the opened computation.

[`SSEID.ans`](SSEID.lean#L159) · [`SSEID.Protocol.localY`](Paper/Round.lean#L63) · [`SSEID.Protocol.message_sum`](Paper/Round.lean#L88)

### [(22.8)](pdf/sse-decidability-identification.tex#L12634) · Definition · [Page 174](pdf/sse-decidability-identification.pdf#page=174)

The commitment combines the generated pad and the Toeplitz image of the encoded view.

[`SSEID.Binding.toe`](Binding.lean#L29) · [`SSEID.Binding.commit`](Binding.lean#L112) · [`SSEID.Protocol.commitment`](Paper/Commitment.lean#L63)

### [(22.9)](pdf/sse-decidability-identification.tex#L12660) · Bound · [Page 175](pdf/sse-decidability-identification.pdf#page=175)

A single sampling event covers the whole session. The cardinality bound includes all nonzero view differences.

[`SSEID.Binding.bad_card`](Binding.lean#L197) · [`SSEID.Binding.bad_probability`](Paper/Commitment.lean#L27) · [`SSEID.Protocol.session_binding`](Paper/Commitment.lean#L66)

### [(22.10)](pdf/sse-decidability-identification.tex#L12778) · Bound · [Page 176](pdf/sse-decidability-identification.pdf#page=176)

The statistical term counts failed guesses. The second term charges the computational replacements.

[`SSEID.Protocol.Plan.simulation_gap`](Paper/Sequential.lean#L144) · [`SSEID.Protocol.Learning.bound`](Paper/Experiments.lean#L69) · [`SSEID.Protocol.Wire.Framed.run_eq`](Paper/FramedLearning.lean#L17) · [`SSEID.Protocol.Wire.Framed.simulate_eq`](Paper/FramedSimulation.lean#L22) · [`SSEID.Protocol.Wire.Framed.simulation_gap`](Paper/FramedSimulation.lean#L34)

### [(22.11)](pdf/sse-decidability-identification.tex#L12840) · Bound · [Page 177](pdf/sse-decidability-identification.pdf#page=177)

The inequality in Lean bounds acceptance above by extraction success plus the two errors.

[`SSEID.Protocol.Prover.extraction_gap`](Paper/Knowledge.lean#L165) · [`SSEID.Protocol.Prover.finite_extraction`](Paper/ExtractionTape.lean#L93) · [`SSEID.Protocol.Wire.Framed.fresh_eq`](Paper/FramedAccept.lean#L36) · [`SSEID.Protocol.Wire.Framed.additive`](Paper/FramedAccept.lean#L41)

### [(22.12)](pdf/sse-decidability-identification.tex#L12859) · Bound · [Page 178](pdf/sse-decidability-identification.pdf#page=178)

The success probabilities average over enrollment and fresh session randomness.

[`SSEID.Protocol.activeError`](Paper/Active.lean#L57) · [`SSEID.Protocol.Adversary.active_bound`](Paper/Active.lean#L132) · [`SSEID.Protocol.Adversary.public_bound`](Paper/PublicTape.lean#L75) · [`SSEID.Protocol.Wire.Framed.probability_eq`](Paper/FramedTraining.lean#L43) · [`SSEID.Protocol.Wire.Framed.active`](Paper/FramedActive.lean#L15)

### [(22.13)](pdf/sse-decidability-identification.tex#L12878) · Identity · [Page 178](pdf/sse-decidability-identification.pdf#page=178)

The session count includes the initial Toeplitz description and the fixed-width challenges.

[`SSEID.Params.sessionBits`](Paper/Parameters.lean#L44) · [`SSEID.Protocol.Wire.bits`](Paper/Wire.lean#L48) · [`SSEID.Params.communication_bounds`](Paper/Cost.lean#L114) · [`SSEID.Protocol.Wire.Framed.review_image`](Paper/FramedRecovery.lean#L21) · [`SSEID.Protocol.Wire.Framed.accepted_size`](Paper/FramedRecovery.lean#L35) · [`SSEID.Protocol.Wire.Framed.length_exact`](Paper/FramedLength.lean#L18)
