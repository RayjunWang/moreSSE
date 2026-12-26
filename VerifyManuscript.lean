import Paper
import Lean.Util.CollectAxioms

/-!
# Transitive dependency check for the manuscript

After `lake build Paper`, run `lake env lean -DwarningAsError=true VerifyManuscript.lean`.
Scan the full imported project, including auxiliary declarations. Fail on any axiom
outside the three standard ones below. This checks proof dependencies. Explicit
hypotheses, including average-case hardness in the identification result, are
part of the types and are not axioms.
-/
set_option autoImplicit false

open Lean

private def fromManuscript (modName : Name) : Bool :=
  [`Paper, `SSE, `SSEID, `Binding, `Solutions, `Definitions].any fun n =>
    n.isPrefixOf modName

run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut modules : Nat := 0
  let mut declarations : Nat := 0
  let mut theorems : Nat := 0
  for modName in env.header.moduleNames, data in env.header.moduleData do
    if fromManuscript modName then
      modules := modules + 1
      for ci in data.constants do
        declarations := declarations + 1
        if let .thmInfo _ := ci then
          theorems := theorems + 1
        for ax in (← collectAxioms ci.name) do
          unless allowed.contains ax do
            throwError "{modName} / {ci.name} depends on {ax}"
  if theorems == 0 then throwError "No project theorems found"
  logInfo m!"Checked {modules} imported modules and {declarations} constants, including {theorems} theorem constants (with generated auxiliaries). Allowed dependencies: {allowed}."

#print axioms WilliamsSSE.strongShiftEquivalence_decidable
#print axioms WilliamsSSE.Paper.Recognize.solver
#print axioms SSEID.Circuit.identification
#check WilliamsSSE.Paper.Recognize.solver
#check SSEID.Circuit.identification
#print axioms WilliamsSSE.Paper.Saturation.index
#print axioms WilliamsSSE.Paper.Listing.representatives
#check WilliamsSSE.Paper.Listing.representatives
#print axioms WilliamsSSE.Paper.Joint.Classifier.orbits
#print axioms WilliamsSSE.Paper.Dilation.sharp
#print axioms WilliamsSSE.Paper.Dilation.Scalar.scalar
#check WilliamsSSE.Paper.Dilation.sharp
#check WilliamsSSE.Paper.Dilation.Scalar.scalar

#print axioms WilliamsSSE.Paper.Factorial.family
#check WilliamsSSE.Paper.Factorial.family

#print axioms WilliamsSSE.Paper.Forms.semisimple
#check WilliamsSSE.Paper.Forms.semisimple
#check WilliamsSSE.Paper.Forms.classes
#check WilliamsSSE.Paper.Forms.isomorphism
#check WilliamsSSE.Paper.Forms.automorphisms
#check WilliamsSSE.Paper.Forms.total_bits

#print axioms WilliamsSSE.Paper.Frames.Through.positive
#check WilliamsSSE.Paper.Frames.Through.positive
#print axioms WilliamsSSE.Paper.Radical.delay
#check WilliamsSSE.Paper.Radical.delay
#check WilliamsSSE.Paper.Radical.count

#print axioms WilliamsSSE.Paper.Local.localized
#check WilliamsSSE.Paper.Local.localized
#check WilliamsSSE.Paper.Local.isomorphism
#check WilliamsSSE.Paper.Local.automorphisms
#check WilliamsSSE.Paper.Local.total_bits
#check WilliamsSSE.Paper.Local.selected

#print axioms WilliamsSSE.Paper.Corner.decide
#check WilliamsSSE.Paper.Address.recognizes
#check WilliamsSSE.Paper.Address.resources
#check WilliamsSSE.Paper.Address.graph_reduce
#check WilliamsSSE.Paper.Address.congruence_size
#check WilliamsSSE.Paper.Corner.decide
#check WilliamsSSE.Paper.Corner.generates
#check WilliamsSSE.Paper.Local.prescribed

#print axioms WilliamsSSE.Paper.Corner.all_images
#check WilliamsSSE.Paper.Corner.basis
#check WilliamsSSE.Paper.Corner.measured
#check WilliamsSSE.Paper.Corner.Den.clear
#check WilliamsSSE.Paper.Corner.routed
#check WilliamsSSE.Paper.Corner.loops
#check WilliamsSSE.Paper.Corner.Reduction.lift
#check WilliamsSSE.Paper.Corner.Reduction.kernel
#check WilliamsSSE.Paper.Corner.universal
#check WilliamsSSE.Paper.Corner.all_images

#print axioms WilliamsSSE.Paper.Corner.witness
#check WilliamsSSE.Paper.Corner.witness

#print axioms WilliamsSSE.Paper.Orbit.orbit
#check WilliamsSSE.Paper.Orbit.inspect_eq
#check WilliamsSSE.Paper.Orbit.principal
#check WilliamsSSE.Paper.Orbit.phase_complete
#check WilliamsSSE.Paper.Orbit.Input.criterion
#check WilliamsSSE.Paper.Orbit.stop_bits
#check WilliamsSSE.Paper.Orbit.orbit

#print axioms WilliamsSSE.Paper.PosLag.bounded
#check WilliamsSSE.Paper.PosLag.criterion
#check WilliamsSSE.Paper.PosLag.bounded

#print axioms WilliamsSSE.Paper.PerronTest.column_test
#check WilliamsSSE.Paper.PerronTest.column_test
#check WilliamsSSE.Paper.PerronTest.Approx.decide_sign
#check WilliamsSSE.Paper.PerronTest.dot_test

#print axioms WilliamsSSE.Paper.PerronTest.orbit_test
#check WilliamsSSE.Paper.PerronTest.orbit_test
#check WilliamsSSE.Paper.PerronTest.stability_iff
#check WilliamsSSE.Paper.PerronTest.scalar_test
#check WilliamsSSE.Paper.Pivot.chosen
#print axioms WilliamsSSE.Paper.PosLag.lag_test
#check WilliamsSSE.Paper.PosLag.lag_test

#print axioms WilliamsSSE.Paper.IntegralDet.verified
#check WilliamsSSE.Paper.IntegralDet.verified
#print axioms WilliamsSSE.Paper.IntegerAlgorithm.orbitPossible_iff
#check WilliamsSSE.Paper.IntegerAlgorithm.orbitPossible_iff
#check WilliamsSSE.Paper.IntegerAlgorithm.lagPossible_iff
#print axioms WilliamsSSE.Paper.IntegerAlgorithm.stationary_iff
#check WilliamsSSE.Paper.IntegerAlgorithm.stationary_iff
#check WilliamsSSE.Paper.Stationary.fixed_lag_iff
#check WilliamsSSE.Paper.Stationary.specified_inverse

#print axioms WilliamsSSE.Paper.Prescription.verify_iff
#check WilliamsSSE.Paper.Prescription.transfer_eq
#check WilliamsSSE.Paper.Prescription.one_iff
#check WilliamsSSE.Paper.Prescription.verify_iff
#print axioms WilliamsSSE.Paper.Prescription.whole
#check WilliamsSSE.Paper.Prescription.whole

#print axioms WilliamsSSE.Paper.ImageBasis.literal
#check WilliamsSSE.Paper.ImageBasis.basis
#check WilliamsSSE.Paper.ImageBasis.coordinate
#check WilliamsSSE.Paper.ImageBasis.literal
#check WilliamsSSE.Paper.ImageBasis.Path.evaluate
#check WilliamsSSE.Paper.Prescription.comparison
#print axioms WilliamsSSE.Paper.Prescription.periodic_iff
#check WilliamsSSE.Paper.Prescription.signed_reduction
#check WilliamsSSE.Paper.Prescription.periodic_iff
#print axioms WilliamsSSE.Paper.Prescription.execute_iff
#check WilliamsSSE.Paper.Prescription.execute_iff

#print axioms WilliamsSSE.Paper.Residues.exact_modulus
#check WilliamsSSE.Paper.Residues.divisible
#check WilliamsSSE.Paper.Residues.perturb
#check WilliamsSSE.Paper.Residues.exact_modulus
#check WilliamsSSE.Paper.Residues.common_iff

#print axioms WilliamsSSE.Paper.Scan.exact_modulus
#check WilliamsSSE.Paper.Scan.legal
#check WilliamsSSE.Paper.Scan.stable
#check WilliamsSSE.Paper.Scan.evaluated
#check WilliamsSSE.Paper.Scan.exact_modulus
#check WilliamsSSE.Paper.Scan.common_iff

#print axioms WilliamsSSE.Paper.Coefficients.lift
#check WilliamsSSE.Paper.Coefficients.layer
#check WilliamsSSE.Paper.Coefficients.Split.excision
#check WilliamsSSE.Paper.Coefficients.lift
#check WilliamsSSE.Paper.Coefficients.generated
#print axioms WilliamsSSE.Paper.Coefficients.kernel
#check WilliamsSSE.Paper.Coefficients.kernel
#check WilliamsSSE.Paper.Coefficients.criterion
#print axioms WilliamsSSE.Paper.Coefficients.formula
#check WilliamsSSE.Paper.Coefficients.formula
#check WilliamsSSE.Paper.Coefficients.symbol
#check WilliamsSSE.Paper.Coefficients.exact_isomorphism

#print axioms WilliamsSSE.Paper.Coefficients.quotient
#check WilliamsSSE.Paper.Coefficients.seriesEquiv
#check WilliamsSSE.Paper.Coefficients.action
#check WilliamsSSE.Paper.Coefficients.coordinateIso
#check WilliamsSSE.Paper.Coefficients.quotient
#check WilliamsSSE.Paper.Coefficients.bijective

#print axioms WilliamsSSE.Paper.TriangleSymbol.product
#check WilliamsSSE.Paper.TriangleSymbol.product
#check WilliamsSSE.Paper.Residues.digit_product
#check WilliamsSSE.Paper.Residues.digit_power
#check WilliamsSSE.Paper.Residues.monomials
#check WilliamsSSE.Paper.Residues.too_high

#print axioms WilliamsSSE.Paper.TriangleSymbol.interchange
#check WilliamsSSE.Paper.TriangleSymbol.common_first
#check WilliamsSSE.Paper.TriangleSymbol.common_last
#check WilliamsSSE.Paper.TriangleSymbol.split
#check WilliamsSSE.Paper.TriangleSymbol.multiply
#check WilliamsSSE.Paper.TriangleSymbol.pivot
#check WilliamsSSE.Paper.TriangleSymbol.recorded
#check WilliamsSSE.Paper.TriangleSymbol.interchange
#check WilliamsSSE.Paper.TriangleSymbol.block
#check WilliamsSSE.Paper.TriangleSymbol.loop

#print axioms WilliamsSSE.Paper.Sorting.endpoint
#check WilliamsSSE.Paper.TriangleSymbol.negative
#check WilliamsSSE.Paper.Sorting.Reading.sorting
#check WilliamsSSE.Paper.Sorting.by_count
#check WilliamsSSE.Paper.Sorting.endpoint

#print axioms WilliamsSSE.Paper.Euler.euler
#check WilliamsSSE.Paper.Euler.bijective
#check WilliamsSSE.Paper.Euler.coefficient
#check WilliamsSSE.Paper.Euler.euler
#check WilliamsSSE.Paper.Euler.system
#check WilliamsSSE.Paper.Euler.below
#check WilliamsSSE.Paper.Euler.diagonal_entry
#check WilliamsSSE.Paper.Euler.system_unique
#check WilliamsSSE.Paper.Euler.phi_formula
#print axioms WilliamsSSE.Paper.Euler.formula
#check WilliamsSSE.Paper.Euler.formula

#print axioms WilliamsSSE.Paper.SchurLift.price_formula
#check WilliamsSSE.Paper.SchurLift.collect
#check WilliamsSSE.Paper.SchurLift.adjacent
#check WilliamsSSE.Paper.SchurLift.block
#check WilliamsSSE.Paper.SchurLift.rectangular
#check WilliamsSSE.Paper.SchurLift.price_formula

#print axioms WilliamsSSE.Paper.SchurLift.relative
#check WilliamsSSE.Paper.SchurLift.sweep
#check WilliamsSSE.Paper.SchurLift.relative
#check WilliamsSSE.Paper.SchurLift.Active.productX
#check WilliamsSSE.Paper.SchurLift.Active.productY
#check WilliamsSSE.Paper.SchurLift.action
#check WilliamsSSE.Paper.SchurLift.product_det
#check WilliamsSSE.Paper.SchurLift.normalizer
#check WilliamsSSE.Paper.SchurLift.chart_preserves
#check WilliamsSSE.Paper.SchurLift.comparison_drop
#print axioms WilliamsSSE.Paper.Transport.Arrow.observed
#check WilliamsSSE.Paper.Transport.Arrow.observed
#check WilliamsSSE.Paper.Transport.letter
#check WilliamsSSE.Paper.Transport.comparison
#check WilliamsSSE.Paper.Transport.step
#check WilliamsSSE.Paper.Scan.identity

#print axioms WilliamsSSE.Paper.Transport.Path.realizes
#check WilliamsSSE.Paper.Transport.Path.models
#check WilliamsSSE.Paper.Transport.Path.sg
#check WilliamsSSE.Paper.Transport.Path.chain
#check WilliamsSSE.Paper.Transport.Path.realizes

#print axioms WilliamsSSE.Paper.Transport.compare
#check WilliamsSSE.Paper.Transport.Access.companion
#check WilliamsSSE.Paper.Transport.equal_groups
#check WilliamsSSE.Paper.Transport.compare
#check WilliamsSSE.Paper.Transport.pad
#check WilliamsSSE.Paper.Transport.Can.row
#check WilliamsSSE.Paper.Transport.Can.column

#print axioms WilliamsSSE.Paper.Transport.diag_result
#check WilliamsSSE.Paper.Transport.separate_inner
#check WilliamsSSE.Paper.Transport.diag_empty
#check WilliamsSSE.Paper.Transport.diag_result

#print axioms WilliamsSSE.Paper.Transport.fork_pass
#check WilliamsSSE.Paper.Transport.Access.exchange
#check WilliamsSSE.Paper.Transport.fork_pair
#check WilliamsSSE.Paper.Transport.detach_value
#check WilliamsSSE.Paper.Transport.fork_pass
#print axioms WilliamsSSE.Paper.Transport.peel_all
#check WilliamsSSE.Paper.Transport.peel_all
#check WilliamsSSE.Paper.Transport.lengths

#print axioms WilliamsSSE.Paper.Transport.Blueprint.normalize
#check WilliamsSSE.Paper.Transport.extract_one
#check WilliamsSSE.Paper.Transport.extract_all
#check WilliamsSSE.Paper.Transport.pull_sort
#check WilliamsSSE.Paper.Transport.allocate
#check WilliamsSSE.Paper.Transport.Allocated.origin
#check WilliamsSSE.Paper.Transport.design
#check WilliamsSSE.Paper.Transport.Blueprint.normalize

#print axioms WilliamsSSE.Paper.Transport.pivot_formula
#check WilliamsSSE.Paper.Transport.Output.unique
#check WilliamsSSE.Paper.Transport.Pass.result
#check WilliamsSSE.Paper.Transport.sorted_cost
#check WilliamsSSE.Paper.Transport.Allocated.finish
#check WilliamsSSE.Paper.Transport.Blueprint.finish
#check WilliamsSSE.Paper.Transport.Output.determinant
#check WilliamsSSE.Paper.Transport.same_lengths
#check WilliamsSSE.Paper.Transport.Blueprint.matching
#check WilliamsSSE.Paper.Transport.pivot_formula

#print axioms WilliamsSSE.Paper.Transport.evaluation
#check WilliamsSSE.Paper.Transport.diag_precision
#check WilliamsSSE.Paper.Transport.Blueprint.truncate
#check WilliamsSSE.Paper.Transport.Blueprint.cost_eq
#check WilliamsSSE.Paper.Transport.crossing_lists
#check WilliamsSSE.Paper.Transport.pivot_product
#check WilliamsSSE.Paper.Transport.exponent_nonneg
#check WilliamsSSE.Paper.Transport.Blueprint.evaluation
#check WilliamsSSE.Paper.Transport.evaluation
#check WilliamsSSE.Paper.Transport.signed_sum

#print axioms WilliamsSSE.Paper.Transport.sg_comparison
#print axioms WilliamsSSE.Paper.Transport.exact_pivot
#check WilliamsSSE.Paper.Transport.same_signal
#check WilliamsSSE.Paper.Transport.neutral_value
#check WilliamsSSE.Paper.Transport.Follows.value
#check WilliamsSSE.Paper.Transport.Access.matches
#check WilliamsSSE.Paper.Transport.Recorded.intrinsic
#check WilliamsSSE.Paper.Transport.recorded
#check WilliamsSSE.Paper.Transport.corrected
#check WilliamsSSE.Paper.Transport.sg_comparison
#check WilliamsSSE.Paper.Transport.exact_pivot

#print axioms WilliamsSSE.Paper.Second.Sparse.detect
#check WilliamsSSE.Paper.Second.formula
#check WilliamsSSE.Paper.Second.crossing_eq
#check WilliamsSSE.Paper.Second.arithmetic
#check WilliamsSSE.Paper.Second.endpoint_zero
#check WilliamsSSE.Paper.Second.Sparse.trivial
#check WilliamsSSE.Paper.Second.Sparse.detect

#print axioms WilliamsSSE.Paper.Central.self_test
#print axioms WilliamsSSE.Paper.Central.Model5.result
#print axioms WilliamsSSE.Paper.Central.Model7.result
#check WilliamsSSE.Paper.Central.self_test
#check WilliamsSSE.Paper.Central.ordered_sign
#check WilliamsSSE.Paper.Central.irreducible_poly
#check WilliamsSSE.Paper.Central.profile
#check WilliamsSSE.Paper.Central.Model5.rank_bound
#check WilliamsSSE.Paper.Central.Model7.rank_bound
#check WilliamsSSE.Paper.Central.Model5.vanishing
#check WilliamsSSE.Paper.Central.Model7.vanishing
#check WilliamsSSE.Paper.Central.word_of_letter
#check WilliamsSSE.Paper.Central.delayed_lag
#check WilliamsSSE.Paper.Central.flat_of_charge
#check WilliamsSSE.Paper.Central.Flat.separates
#check WilliamsSSE.Paper.Central.Flat.realized
#check WilliamsSSE.Paper.Central.classification
#check WilliamsSSE.Paper.Central.marker
#check WilliamsSSE.Paper.Central.Model5.tail
#check WilliamsSSE.Paper.Central.Model7.tail
#check WilliamsSSE.Paper.Central.Model5.binary
#check WilliamsSSE.Paper.Central.Model5.result
#check WilliamsSSE.Paper.Central.Model7.result

#print axioms WilliamsSSE.Paper.Theta.product
#print axioms WilliamsSSE.Paper.Theta.Bound.same
#check WilliamsSSE.Paper.Theta.value
#check WilliamsSSE.Paper.Theta.product
#check WilliamsSSE.Paper.Theta.power
#check WilliamsSSE.Paper.Theta.scale_value
#check WilliamsSSE.Paper.Theta.two
#check WilliamsSSE.Paper.Theta.three
#check WilliamsSSE.Paper.Theta.Bound.same

#print axioms WilliamsSSE.Paper.Collar.label
#check WilliamsSSE.Paper.Collar.quiet
#check WilliamsSSE.Paper.Collar.row
#check WilliamsSSE.Paper.Collar.Fold.rows
#check WilliamsSSE.Paper.Collar.free
#check WilliamsSSE.Paper.Collar.corrected
#check WilliamsSSE.Paper.Collar.clean_left
#check WilliamsSSE.Paper.Collar.label

#print axioms WilliamsSSE.Paper.SmallGraphs.nine_result
#print axioms WilliamsSSE.Paper.SmallGraphs.ten_result
#check WilliamsSSE.Paper.SmallGraphs.Data.lag
#check WilliamsSSE.Paper.SmallGraphs.Data.index
#check WilliamsSSE.Paper.SmallGraphs.nine_factor
#check WilliamsSSE.Paper.SmallGraphs.ten_factor
#check WilliamsSSE.Paper.SmallGraphs.odd_label
#check WilliamsSSE.Paper.SmallGraphs.plus_label
#check WilliamsSSE.Paper.SmallGraphs.minus_label
#check WilliamsSSE.Paper.SmallGraphs.quartic_evaluation
#check WilliamsSSE.Paper.SmallGraphs.cubic_evaluation
#check WilliamsSSE.Paper.SmallGraphs.quartic_unit
#check WilliamsSSE.Paper.SmallGraphs.cubic_nonunit
#check WilliamsSSE.Paper.SmallGraphs.group10
#check WilliamsSSE.Paper.SmallGraphs.short10
#check WilliamsSSE.Paper.SmallGraphs.nine_result
#check WilliamsSSE.Paper.SmallGraphs.ten_result

#print axioms WilliamsSSE.Paper.Spectral.spectral_zero
#print axioms WilliamsSSE.Paper.Spectral.spectral_sharp
#check WilliamsSSE.Paper.Spectral.compatible
#check WilliamsSSE.Paper.Spectral.scale_action
#check WilliamsSSE.Paper.Spectral.four
#check WilliamsSSE.Paper.Spectral.block_price
#check WilliamsSSE.Paper.Spectral.dilation
#check WilliamsSSE.Paper.Spectral.power_vanishes
#check WilliamsSSE.Paper.Spectral.lattice_basis
#check WilliamsSSE.Paper.Spectral.Divisible.lag
#check WilliamsSSE.Paper.Spectral.vanishing
#check WilliamsSSE.Paper.Spectral.signed_zero
#check WilliamsSSE.Paper.Spectral.spectral_zero
#check WilliamsSSE.Paper.Spectral.prime_count
#check WilliamsSSE.Paper.Spectral.prime_time
#check WilliamsSSE.Paper.Spectral.four_sharp
#check WilliamsSSE.Paper.Spectral.spectral_sharp

#print axioms WilliamsSSE.Paper.Upper.additivity
#check WilliamsSSE.Paper.Upper.Rectangle.injective
#check WilliamsSSE.Paper.Upper.factor_word
#check WilliamsSSE.Paper.Upper.pair_lifts
#check WilliamsSSE.Paper.Upper.Certified.additive
#check WilliamsSSE.Paper.Upper.certificate
#check WilliamsSSE.Paper.Upper.additivity
#check WilliamsSSE.Paper.Upper.value_transport

#print axioms WilliamsSSE.Paper.LatticeCharacter.exact_character
#print axioms WilliamsSSE.Paper.LatticeCharacter.independent
#check WilliamsSSE.Paper.LatticeCharacter.theta_basis
#check WilliamsSSE.Paper.LatticeCharacter.theta_mul
#check WilliamsSSE.Paper.LatticeCharacter.exact_character
#check WilliamsSSE.Paper.LatticeCharacter.Simple.powers
#check WilliamsSSE.Paper.LatticeCharacter.Simple.resolution
#check WilliamsSSE.Paper.LatticeCharacter.pullback
#check WilliamsSSE.Paper.LatticeCharacter.simple_factor
#check WilliamsSSE.Paper.LatticeCharacter.finite_index
#check WilliamsSSE.Paper.LatticeCharacter.Carries.cover
#check WilliamsSSE.Paper.LatticeCharacter.independent

#print axioms WilliamsSSE.Paper.LatticeCharacter.Admits.independent
#print axioms WilliamsSSE.Paper.LatticeCharacter.Admits.on_exact
#print axioms WilliamsSSE.Paper.LatticeCharacter.Admits.unipotent
#print axioms WilliamsSSE.Paper.LatticeCharacter.Admits.in_basis
#check WilliamsSSE.Paper.LatticeCharacter.Measured.unique
#check WilliamsSSE.Paper.LatticeCharacter.Delayed.unique
#check WilliamsSSE.Paper.LatticeCharacter.Delayed.of_lattice
#check WilliamsSSE.Paper.LatticeCharacter.Measured.split
#check WilliamsSSE.Paper.LatticeCharacter.Delayed.split
#check WilliamsSSE.Paper.LatticeCharacter.Delayed.unipotent
#check WilliamsSSE.Paper.LatticeCharacter.Admits.clear
#check WilliamsSSE.Paper.LatticeCharacter.full_iff
#check WilliamsSSE.Paper.LatticeCharacter.Admits.independent
#check WilliamsSSE.Paper.LatticeCharacter.Admits.on_exact
#check WilliamsSSE.Paper.LatticeCharacter.Admits.unipotent
#check WilliamsSSE.Paper.LatticeCharacter.Admits.in_basis

#print axioms WilliamsSSE.Paper.LatticeCharacter.xi_mul
#print axioms WilliamsSSE.Paper.LatticeCharacter.Reflects.almost
#print axioms WilliamsSSE.Paper.LatticeCharacter.Measured.simple_scalar
#check WilliamsSSE.Paper.LatticeCharacter.unitGroup
#check WilliamsSSE.Paper.LatticeCharacter.unitCharacter
#check WilliamsSSE.Paper.LatticeCharacter.xi_delayed
#check WilliamsSSE.Paper.LatticeCharacter.xi_mul
#check WilliamsSSE.Paper.LatticeCharacter.xi_integral
#check WilliamsSSE.Paper.LatticeCharacter.Reflects.almost
#check WilliamsSSE.Paper.LatticeCharacter.Measured.reading
#check WilliamsSSE.Paper.LatticeCharacter.Measured.on_based
#check WilliamsSSE.Paper.LatticeCharacter.Measured.integral
#check WilliamsSSE.Paper.LatticeCharacter.Regular.irreducible
#check WilliamsSSE.Paper.LatticeCharacter.NoSubspace.power
#check WilliamsSSE.Paper.LatticeCharacter.NoSubspace.based
#check WilliamsSSE.Paper.LatticeCharacter.Measured.simple_scalar

#print axioms WilliamsSSE.Paper.Primary.Exact.extend_det
#print axioms WilliamsSSE.Paper.Primary.primaryDet_on_scalar
#check WilliamsSSE.Paper.Primary.Exact.product
#check WilliamsSSE.Paper.Primary.Exact.extend_det
#check WilliamsSSE.Paper.Primary.exponent
#check WilliamsSSE.Paper.Primary.primaryDet_on_scalar

#print axioms WilliamsSSE.Paper.LatticeCharacter.determinant_formula
#print axioms WilliamsSSE.Paper.LatticeCharacter.stationary_determinant
#check WilliamsSSE.Paper.LatticeCharacter.Atom.scalar_formula
#check WilliamsSSE.Paper.LatticeCharacter.Formula
#check WilliamsSSE.Paper.LatticeCharacter.Measured.formula
#check WilliamsSSE.Paper.LatticeCharacter.Delayed.formula
#check WilliamsSSE.Paper.LatticeCharacter.Representatives
#check WilliamsSSE.Paper.LatticeCharacter.representatives_exist
#check WilliamsSSE.Paper.LatticeCharacter.determinant_formula
#check WilliamsSSE.Paper.LatticeCharacter.stationary_determinant

#print axioms WilliamsSSE.Paper.Corner.short_lag
#print axioms WilliamsSSE.Paper.Corner.lag_realizes
#check WilliamsSSE.Paper.Corner.close_pair
#check WilliamsSSE.Paper.Corner.positive_pieces
#check WilliamsSSE.Paper.Corner.lift_pieces
#check WilliamsSSE.Paper.Corner.Factored.both
#check WilliamsSSE.Paper.Corner.short_lag
#check WilliamsSSE.Paper.Comparisons.card_states
#check WilliamsSSE.Paper.Corner.continuation
#check WilliamsSSE.Paper.Corner.lag_realizes

#print axioms WilliamsSSE.Paper.ShortLag.short_lag
#print axioms WilliamsSSE.Paper.ShortLag.shift
#print axioms WilliamsSSE.Paper.ShortLag.strong
#print axioms WilliamsSSE.Paper.ShortLag.single
#check WilliamsSSE.Paper.StableOrder.Projection.bounds
#check WilliamsSSE.Paper.Elimination.solve
#check WilliamsSSE.Paper.StableOrder.sized_basis
#check WilliamsSSE.Paper.StableOrder.reduce_basis
#check WilliamsSSE.Paper.PhaseColor.visible
#check WilliamsSSE.Paper.StableOrder.rational_lag
#check WilliamsSSE.Paper.ShortLag.explicit
#check WilliamsSSE.Paper.ShortLag.short_lag
#check WilliamsSSE.Paper.ShortLag.shift
#check WilliamsSSE.Paper.ShortLag.strong
#check WilliamsSSE.Paper.ShortLag.single

#print axioms WilliamsSSE.Paper.Machine.deliver
#print axioms WilliamsSSE.Paper.Machine.Journey.prescribed
#print axioms WilliamsSSE.Paper.Machine.explicit_test
#print axioms WilliamsSSE.Paper.Machine.Binary.decision
#check WilliamsSSE.Paper.Machine.Run.evaluates
#check WilliamsSSE.Paper.Machine.Can.implementation
#check WilliamsSSE.Paper.Machine.PSPACE.decision
#check WilliamsSSE.Paper.Machine.Stock.prepare
#check WilliamsSSE.Paper.Machine.deliver
#check WilliamsSSE.Paper.Machine.signs_test
#check WilliamsSSE.Paper.Machine.recurrent_test
#check WilliamsSSE.Paper.Machine.prescribed_of_primitive
#check WilliamsSSE.Paper.Machine.Journey.primitive
#check WilliamsSSE.Paper.Machine.Journey.live_data
#check WilliamsSSE.Paper.Machine.explicit_test
#check WilliamsSSE.Paper.Machine.Binary.injective
#check WilliamsSSE.Paper.Machine.Binary.bounds
#check WilliamsSSE.Paper.Machine.Binary.polynomial_space
#check WilliamsSSE.Paper.Machine.Binary.decision

#check WilliamsSSE.Paper.RatioSign.balance
#check WilliamsSSE.Paper.RatioSign.cells

#print axioms WilliamsSSE.Paper.Machine.Bit.sse_machine
#print axioms WilliamsSSE.Paper.Machine.Bit.config_time
#check WilliamsSSE.Paper.Machine.Bit.Track.time
#check WilliamsSSE.Paper.Machine.Bit.Track.expTime
#check WilliamsSSE.Paper.Machine.Bit.Exec.simulate
#check WilliamsSSE.Paper.Machine.Bit.Work.compute
#check WilliamsSSE.Paper.Machine.Bit.VisibleState.step
#check WilliamsSSE.Paper.Machine.Bit.execution
#check WilliamsSSE.Paper.Machine.Bit.closed
#check WilliamsSSE.Paper.Machine.Bit.implement
#check WilliamsSSE.Paper.Machine.Bit.input_length
#check WilliamsSSE.Paper.Machine.Bit.sse_machine
#check WilliamsSSE.Paper.Machine.Bit.config_time

#check WilliamsSSE.Paper.Comparison.compress

#print axioms WilliamsSSE.Paper.Fast.orbit_machine
#check WilliamsSSE.Paper.Fast.Polytime
#check WilliamsSSE.Paper.Fast.Tick.execute
#check WilliamsSSE.Paper.Fast.Quick.fold
#check WilliamsSSE.Paper.Fast.Quick.descend
#check WilliamsSSE.Paper.Fast.Entries.pow
#check WilliamsSSE.Paper.Fast.Entries.det
#check WilliamsSSE.Paper.Fast.Entries.adj
#check WilliamsSSE.Paper.Fast.Samples.judge
#check WilliamsSSE.Paper.Fast.Table.scalar
#check WilliamsSSE.Paper.Fast.Entries.orbitTest
#check WilliamsSSE.Paper.Fast.Entries.orbitPossible
#check WilliamsSSE.Paper.Fast.Entries.orbit
#check WilliamsSSE.Paper.Fast.orbit_machine

#print axioms WilliamsSSE.Paper.Fast.orbit_time
#check WilliamsSSE.Paper.Fast.orbit_injective
#check WilliamsSSE.Paper.Fast.orbit_bits
#check WilliamsSSE.Paper.Fast.orbit_time

#print axioms WilliamsSSE.Paper.Fast.stationary_time
#print axioms WilliamsSSE.Paper.Fast.lag_time
#check WilliamsSSE.Paper.Fast.Entries.pivot
#check WilliamsSSE.Paper.Fast.Entries.lagPossible
#check WilliamsSSE.Paper.Fast.Entries.stationary
#check WilliamsSSE.Paper.Fast.triple_bits
#check WilliamsSSE.Paper.Fast.triple_injective
#check WilliamsSSE.Paper.Fast.stationary_time
#check WilliamsSSE.Paper.Fast.lag_time

#print axioms WilliamsSSE.Paper.Fast.Series.digit
#print axioms WilliamsSSE.Paper.Fast.approximation_mod
#print axioms WilliamsSSE.Paper.Fast.Route.Packet.class_correct
#print axioms WilliamsSSE.Paper.Fast.Route.report_time
#print axioms WilliamsSSE.Paper.Fast.Route.zero_time
#check WilliamsSSE.Paper.Fast.lower_pow
#check WilliamsSSE.Paper.Fast.jet_coeff
#check WilliamsSSE.Paper.Fast.bound_dvd_cap
#check WilliamsSSE.Paper.Fast.High.remove
#check WilliamsSSE.Paper.Fast.expand_digit
#check WilliamsSSE.Paper.Fast.split_digit
#check WilliamsSSE.Paper.Fast.Series.digit
#check WilliamsSSE.Paper.Fast.Entries.total
#check WilliamsSSE.Paper.Fast.part_power
#check WilliamsSSE.Paper.Fast.approximation_mod
#check WilliamsSSE.Paper.Fast.resolved_diag
#check WilliamsSSE.Paper.Fast.Entries.endpoint
#check WilliamsSSE.Paper.Fast.Entries.census
#check WilliamsSSE.Paper.Fast.Sweep.final_test
#check WilliamsSSE.Paper.Fast.Colors.member
#check WilliamsSSE.Paper.Fast.Route.price_mod
#check WilliamsSSE.Paper.Fast.Route.price_zero
#check WilliamsSSE.Paper.Fast.Route.Packet.bits
#check WilliamsSSE.Paper.Fast.Route.Packet.injective
#check WilliamsSSE.Paper.Fast.Route.Report.injective
#check WilliamsSSE.Paper.Fast.Route.Packet.relations
#check WilliamsSSE.Paper.Fast.Route.Packet.class_correct
#check WilliamsSSE.Paper.Fast.Route.report_time
#check WilliamsSSE.Paper.Fast.Route.zero_time

#print axioms WilliamsSSE.Paper.Fast.ColumnBasis.basis_correct
#print axioms WilliamsSSE.Paper.Fast.Entries.basis
#check WilliamsSSE.Paper.Fast.ColumnBasis.exchange_span
#check WilliamsSSE.Paper.Fast.ColumnBasis.halves
#check WilliamsSSE.Paper.Fast.ColumnBasis.clear_zero
#check WilliamsSSE.Paper.Fast.ColumnBasis.triangular_correct
#check WilliamsSSE.Paper.Fast.ColumnBasis.basis_correct
#check WilliamsSSE.Paper.Fast.Entries.basis

#print axioms WilliamsSSE.Paper.Fast.Stair.primitive_iff
#print axioms WilliamsSSE.Paper.Fast.Stair.primitive_time
#check WilliamsSSE.Paper.Fast.Stair.literal
#check WilliamsSSE.Paper.Fast.Stair.Traced.cost
#check WilliamsSSE.Paper.Fast.Stair.primitive_iff
#check WilliamsSSE.Paper.Fast.Stair.primitive_time

#print axioms WilliamsSSE.Paper.Fast.requested_time
#check WilliamsSSE.Paper.Fast.Reduction.Problem.computed
#check WilliamsSSE.Paper.Fast.Reduction.Ready.run
#check WilliamsSSE.Paper.Fast.Entries.verify
#check WilliamsSSE.Paper.Fast.Entries.requested
#check WilliamsSSE.Paper.Fast.triple_injective
#check WilliamsSSE.Paper.Fast.triple_bits
#check WilliamsSSE.Paper.Fast.requested_time

#print axioms WilliamsSSE.Paper.LowPeriods.kim_roush
#print axioms WilliamsSSE.Paper.LowPeriods.second_four
#check WilliamsSSE.Paper.LowPeriods.second
#check WilliamsSSE.Paper.LowPeriods.third
#check WilliamsSSE.Paper.LowPeriods.sum_one
#check WilliamsSSE.Paper.LowPeriods.sum_two
#check WilliamsSSE.Paper.LowPeriods.sum_three
#check WilliamsSSE.Paper.LowPeriods.count_fixed
#check WilliamsSSE.Paper.LowPeriods.count_two
#check WilliamsSSE.Paper.LowPeriods.count_three
#check WilliamsSSE.Paper.LowPeriods.second_sum
#check WilliamsSSE.Paper.LowPeriods.third_sum
#check WilliamsSSE.Paper.LowPeriods.count_less
#check WilliamsSSE.Paper.LowPeriods.count_le
#check WilliamsSSE.Paper.LowPeriods.inv_diagonal
#check WilliamsSSE.Paper.LowPeriods.turn_diagonal
#check WilliamsSSE.Paper.LowPeriods.kr_natural
#check WilliamsSSE.Paper.LowPeriods.kr_residue
#check WilliamsSSE.Paper.LowPeriods.kim_roush
#check WilliamsSSE.Paper.LowPeriods.second_four

#print axioms WilliamsSSE.Paper.LowPeriods.constant_count
#print axioms WilliamsSSE.Paper.LowPeriods.block_count
#check WilliamsSSE.Paper.LowPeriods.triple_equation
#check WilliamsSSE.Paper.LowPeriods.plus_cases
#check WilliamsSSE.Paper.LowPeriods.minus_cases
#check WilliamsSSE.Paper.LowPeriods.plus_count
#check WilliamsSSE.Paper.LowPeriods.minus_count
#check WilliamsSSE.Paper.LowPeriods.constant_count
#check WilliamsSSE.Paper.LowPeriods.move_const_total
#check WilliamsSSE.Paper.LowPeriods.front_test
#check WilliamsSSE.Paper.LowPeriods.back_test
#check WilliamsSSE.Paper.LowPeriods.both_vary
#check WilliamsSSE.Paper.LowPeriods.flat_source
#check WilliamsSSE.Paper.LowPeriods.flat_target
#check WilliamsSSE.Paper.LowPeriods.cross_sum
#check WilliamsSSE.Paper.LowPeriods.free_count
#check WilliamsSSE.Paper.LowPeriods.row_count
#check WilliamsSSE.Paper.LowPeriods.col_count
#check WilliamsSSE.Paper.LowPeriods.block_count

#print axioms WilliamsSSE.Paper.LowPeriods.signed_three
#print axioms WilliamsSSE.Paper.LowPeriods.third_nine
#check WilliamsSSE.Paper.LowPeriods.free_sum
#check WilliamsSSE.Paper.LowPeriods.row_sum
#check WilliamsSSE.Paper.LowPeriods.col_sum
#check WilliamsSSE.Paper.LowPeriods.block_total
#check WilliamsSSE.Paper.LowPeriods.three_natural
#check WilliamsSSE.Paper.LowPeriods.three_residue
#check WilliamsSSE.Paper.LowPeriods.signed_three
#check WilliamsSSE.Paper.LowPeriods.third_nine

#print axioms WilliamsSSE.Paper.Sharp.sgmod
#print axioms WilliamsSSE.Paper.Sharp.nonnegative
#check WilliamsSSE.Paper.Sharp.period
#check WilliamsSSE.Paper.Sharp.sufficient
#check WilliamsSSE.Paper.Sharp.factorial_sufficient
#check WilliamsSSE.Paper.Sharp.choose_shift
#check WilliamsSSE.Paper.Sharp.beyond_degree
#check WilliamsSSE.Paper.Sharp.shift
#check WilliamsSSE.Paper.Sharp.weight_entries
#check WilliamsSSE.Paper.Sharp.on_sign
#check WilliamsSSE.Paper.Sharp.on_rotation
#check WilliamsSSE.Paper.Sharp.natural
#check WilliamsSSE.Paper.Sharp.signed_rule
#check WilliamsSSE.Paper.Sharp.sgmod
#check WilliamsSSE.Paper.Sharp.nonnegative

#print axioms WilliamsSSE.Paper.Sharp.interpolate_grid
#check WilliamsSSE.Paper.Sharp.choose_signed
#check WilliamsSSE.Paper.Sharp.truncate
#check WilliamsSSE.Paper.Sharp.series_eval
#check WilliamsSSE.Paper.Sharp.separate_degree
#check WilliamsSSE.Paper.Sharp.grid
#check WilliamsSSE.Paper.Sharp.sample_degree
#check WilliamsSSE.Paper.Sharp.interpolate
#check WilliamsSSE.Paper.Sharp.interpolate_grid

#print axioms WilliamsSSE.Paper.Sharp.period_bound
#check WilliamsSSE.Paper.Sharp.prime_period
#check WilliamsSSE.Paper.Sharp.two
#check WilliamsSSE.Paper.Sharp.three
#check WilliamsSSE.Paper.Sharp.period_bound
#check WilliamsSSE.Paper.Sharp.common
#check WilliamsSSE.Paper.Sharp.standard

#print axioms WilliamsSSE.Paper.Layers.comparison
#check WilliamsSSE.Calm.cost
#check WilliamsSSE.Delay.model
#check WilliamsSSE.Delay.mono_row
#check WilliamsSSE.Delay.mono_col
#check WilliamsSSE.Delay.free
#check WilliamsSSE.Delay.vanishing
#check WilliamsSSE.Bridge.Lifts.deep
#check WilliamsSSE.Stack.block_toll
#check WilliamsSSE.Stack.circuit
#check WilliamsSSE.Detection.price_formula
#check WilliamsSSE.Paper.Layers.comparison
#check WilliamsSSE.Paper.Layers.symbol_basis
#check WilliamsSSE.Paper.Transport.recorded
#check WilliamsSSE.Paper.Transport.delta_inverse

#print axioms WilliamsSSE.Paper.RowTest.nine_table
#print axioms WilliamsSSE.Paper.RowTest.ten_table
#check WilliamsSSE.Paper.RowTest.Trace.chain
#check WilliamsSSE.Paper.RowTest.Trace.history
#check WilliamsSSE.Paper.RowTest.Trace.lastBasis
#check WilliamsSSE.Paper.RowTest.Frame.basis
#check WilliamsSSE.Paper.RowTest.History.lastBasis
#check WilliamsSSE.Paper.RowTest.nine_trace
#check WilliamsSSE.Paper.RowTest.nine_table
#check WilliamsSSE.Paper.RowTest.trace_zero
#check WilliamsSSE.Paper.RowTest.trace_one
#check WilliamsSSE.Paper.RowTest.trace_two
#check WilliamsSSE.Paper.RowTest.Table
#check WilliamsSSE.Paper.RowTest.ten_table

#print axioms WilliamsSSE.Paper.Central.Criteria.rank_bound
#print axioms WilliamsSSE.Paper.Central.Criteria.signed_and_ordered
#check WilliamsSSE.Paper.Central.Criteria.poly
#check WilliamsSSE.Paper.Central.Criteria.realRoots
#check WilliamsSSE.Paper.Central.Criteria.rankLimit
#check WilliamsSSE.Paper.Central.Criteria.action
#check WilliamsSSE.Paper.Central.Criteria.represented
#check WilliamsSSE.Paper.Central.Criteria.injective
#check WilliamsSSE.Paper.Central.Criteria.retract
#check WilliamsSSE.Paper.Central.Criteria.torsion_free
#check WilliamsSSE.Paper.Central.Criteria.faithful
#check WilliamsSSE.Paper.Central.Criteria.root_bound
#check WilliamsSSE.Paper.Central.Criteria.project_eq
#check WilliamsSSE.Paper.Central.Criteria.rank_bound
#check WilliamsSSE.Paper.Central.Criteria.complete_of_minor
#check WilliamsSSE.Paper.Central.Criteria.Complete.generates
#check WilliamsSSE.Paper.Central.Criteria.criterion
#check WilliamsSSE.Paper.Central.Criteria.line_action
#check WilliamsSSE.Paper.Central.Criteria.read_zero
#check WilliamsSSE.Paper.Central.Criteria.rootTest_eq
#check WilliamsSSE.Paper.Central.Criteria.signed_and_ordered

#print axioms WilliamsSSE.Paper.RowTest.five_terms
#print axioms WilliamsSSE.Paper.RowTest.seven_bits
#check WilliamsSSE.Paper.RowTest.five_terms
#check WilliamsSSE.Paper.RowTest.seven_bits

#print axioms WilliamsSSE.Paper.Central.Model5.square_basis
#print axioms WilliamsSSE.Paper.Central.Model7.square_basis
#print axioms WilliamsSSE.Paper.Central.Model7.all_determinants
#check WilliamsSSE.Paper.Central.Cyclic.char
#check WilliamsSSE.Paper.Central.Model5.both_char
#check WilliamsSSE.Paper.Central.Model5.det_A
#check WilliamsSSE.Paper.Central.Model5.qh
#check WilliamsSSE.Paper.Central.Model5.q_value
#check WilliamsSSE.Paper.Central.Model5.h_value
#check WilliamsSSE.Paper.Central.Model5.h_nonneg
#check WilliamsSSE.Paper.Central.Model5.simple_roots
#check WilliamsSSE.Paper.Central.Model5.real
#check WilliamsSSE.Paper.Central.Model5.square_basis
#check WilliamsSSE.Paper.Central.Model7.both_char
#check WilliamsSSE.Paper.Central.Model7.det_A
#check WilliamsSSE.Paper.Central.Model7.forward_1
#check WilliamsSSE.Paper.Central.Model7.forward_2
#check WilliamsSSE.Paper.Central.Model7.forward_3
#check WilliamsSSE.Paper.Central.Model7.reverse_mod_1
#check WilliamsSSE.Paper.Central.Model7.reverse_mod_2
#check WilliamsSSE.Paper.Central.Model7.reverse_mod_3
#check WilliamsSSE.Paper.Central.Model7.all_determinants
#check WilliamsSSE.Paper.Central.Model7.simple_roots
#check WilliamsSSE.Paper.Central.Model7.real
#check WilliamsSSE.Paper.Central.Model7.table_det
#check WilliamsSSE.Paper.Central.Model7.minor_eq
#check WilliamsSSE.Paper.Central.Model7.square_basis

#print axioms WilliamsSSE.Paper.Obstruction.mixing
#print axioms WilliamsSSE.Paper.Obstruction.iso
#check WilliamsSSE.Paper.Obstruction.read
#check WilliamsSSE.Paper.Obstruction.periodic
#check WilliamsSSE.Paper.Obstruction.names
#check WilliamsSSE.Paper.Obstruction.read_mem
#check WilliamsSSE.Paper.Obstruction.common
#check WilliamsSSE.Paper.Obstruction.delta
#check WilliamsSSE.Paper.Obstruction.omegaClass
#check WilliamsSSE.Paper.Obstruction.quotient
#check WilliamsSSE.Paper.Obstruction.change
#check WilliamsSSE.Paper.Obstruction.compose
#check WilliamsSSE.Paper.Obstruction.add
#check WilliamsSSE.Paper.Obstruction.trivial
#check WilliamsSSE.Paper.Obstruction.exact
#check WilliamsSSE.Paper.Obstruction.mixing
#check WilliamsSSE.Paper.Obstruction.stops
#check WilliamsSSE.Paper.Obstruction.reduce_val
#check WilliamsSSE.Paper.Obstruction.reduce_image
#check WilliamsSSE.Paper.Obstruction.descend_class
#check WilliamsSSE.Paper.Obstruction.iso

#print axioms WilliamsSSE.Paper.Cuts.realize
#check WilliamsSSE.Paper.Cuts.Tails
#check WilliamsSSE.Paper.Cuts.Plus
#check WilliamsSSE.Paper.Cuts.Minus
#check WilliamsSSE.Paper.Cuts.negative
#check WilliamsSSE.Paper.Cuts.column
#check WilliamsSSE.Paper.Cuts.column_neg
#check WilliamsSSE.Paper.Cuts.later
#check WilliamsSSE.Paper.Cuts.realize
#check WilliamsSSE.Paper.Cuts.on_marks
#check WilliamsSSE.Paper.Cuts.equivalent

#print axioms WilliamsSSE.Paper.Transfer.transfer
#check WilliamsSSE.Paper.Transfer.change_ring
#check WilliamsSSE.Paper.Transfer.transfer

#print axioms WilliamsSSE.Paper.Fibre.criterion
#check WilliamsSSE.Paper.Fibre.dbl_dim
#check WilliamsSSE.Paper.Fibre.Parallel
#check WilliamsSSE.Paper.Fibre.criterion

#print axioms WilliamsSSE.Paper.Boundary.onto
#print axioms WilliamsSSE.Paper.Boundary.depth
#check WilliamsSSE.Paper.Boundary.invariant
#check WilliamsSSE.Paper.Boundary.boundary
#check WilliamsSSE.Paper.Boundary.equal
#check WilliamsSSE.Paper.Boundary.value_eq
#check WilliamsSSE.Paper.Boundary.inverse
#check WilliamsSSE.Paper.Boundary.comparison
#check WilliamsSSE.Paper.Boundary.represented
#check WilliamsSSE.Paper.Boundary.onto
#check WilliamsSSE.Paper.Boundary.depth

#print axioms WilliamsSSE.Paper.Cycles.exchange_relative
#print axioms WilliamsSSE.Paper.Cycles.kernel
#check WilliamsSSE.Paper.Cycles.in_symbols
#check WilliamsSSE.Paper.Cycles.one
#check WilliamsSSE.Paper.Cycles.late
#check WilliamsSSE.Paper.Cycles.half
#check WilliamsSSE.Paper.Cycles.series
#check WilliamsSSE.Paper.Cycles.exchange
#check WilliamsSSE.Paper.Cycles.exchange_relative
#check WilliamsSSE.Paper.Cycles.tick
#check WilliamsSSE.Paper.Cycles.top
#check WilliamsSSE.Paper.Cycles.kernel

#print axioms WilliamsSSE.Paper.Locality.exact_level
#print axioms WilliamsSSE.Paper.Locality.single_height
#print axioms WilliamsSSE.Paper.Locality.transport_words
#print axioms WilliamsSSE.Paper.Locality.pivots
#check WilliamsSSE.Paper.Locality.price
#check WilliamsSSE.Paper.Locality.mirror
#check WilliamsSSE.Paper.Locality.Deep.lift
#check WilliamsSSE.Paper.Locality.Deep.rows
#check WilliamsSSE.Paper.Locality.trace_zero
#check WilliamsSSE.Paper.Locality.Thick.det
#check WilliamsSSE.Paper.Locality.improve
#check WilliamsSSE.Paper.Locality.common
#check WilliamsSSE.Paper.Locality.exact_level
#check WilliamsSSE.Paper.Locality.realize_at
#check WilliamsSSE.Paper.Locality.stationary
#check WilliamsSSE.Paper.Locality.price_eq_vector
#check WilliamsSSE.Paper.Locality.delta_read
#check WilliamsSSE.Paper.Locality.at_level
#check WilliamsSSE.Paper.Locality.matched
#check WilliamsSSE.Paper.Locality.quotient
#check WilliamsSSE.Paper.Locality.higher
#check WilliamsSSE.Paper.Locality.fitted
#check WilliamsSSE.Paper.Locality.single_height
#check WilliamsSSE.Paper.Locality.pivots
#check WilliamsSSE.Paper.Locality.zero_on_word
#check WilliamsSSE.Paper.Locality.transport_words

#print axioms WilliamsSSE.Paper.Parallel.parallel
#print axioms WilliamsSSE.Paper.Parallel.matched
#check WilliamsSSE.Paper.Parallel.growth
#check WilliamsSSE.Paper.Parallel.triple
#check WilliamsSSE.Paper.Parallel.parallel
#check WilliamsSSE.Paper.Parallel.square_trace
#check WilliamsSSE.Paper.Parallel.multiple
#check WilliamsSSE.Paper.Parallel.early
#check WilliamsSSE.Paper.Parallel.later
#check WilliamsSSE.Paper.Parallel.matched

#print axioms WilliamsSSE.Paper.Protected.sparse
#print axioms WilliamsSSE.Paper.Protected.complement
#check WilliamsSSE.Paper.Protected.avoid
#check WilliamsSSE.Paper.Protected.fresh
#check WilliamsSSE.Paper.Protected.protect
#check WilliamsSSE.Paper.Protected.sparse
#check WilliamsSSE.Paper.Protected.complement
#check WilliamsSSE.Paper.Protected.Family.induced
#check WilliamsSSE.Paper.Protected.Family.outside
#check WilliamsSSE.Paper.Protected.logarithmic
#check WilliamsSSE.Paper.Protected.polynomial

#print axioms WilliamsSSE.Paper.Normalization.paired
#print axioms WilliamsSSE.Paper.Normalization.Paired.phases
#check WilliamsSSE.Paper.Normalization.subexponential
#check WilliamsSSE.Paper.Normalization.compare_root
#check WilliamsSSE.Paper.Normalization.choice
#check WilliamsSSE.Paper.Normalization.dimensions
#check WilliamsSSE.Paper.Normalization.translate
#check WilliamsSSE.Paper.Normalization.paired
#check WilliamsSSE.Paper.Normalization.Paired.phases
#check WilliamsSSE.Paper.Normalization.short
#check WilliamsSSE.Paper.Normalization.supply

#print axioms WilliamsSSE.Paper.ReductionLists.quotient
#check WilliamsSSE.Paper.ReductionLists.shorten
#check WilliamsSSE.Paper.ReductionLists.injective_bound
#check WilliamsSSE.Paper.ReductionLists.quotient

#print axioms WilliamsSSE.Paper.Interpolation.polynomial
#print axioms WilliamsSSE.Paper.Interpolation.real_path
#check WilliamsSSE.Paper.Interpolation.Result
#check WilliamsSSE.Paper.Interpolation.polynomial
#check WilliamsSSE.Paper.Interpolation.Multipliers
#check WilliamsSSE.Paper.Interpolation.Result.curves
#check WilliamsSSE.Paper.Interpolation.Deformation
#check WilliamsSSE.Paper.Interpolation.input
#check WilliamsSSE.Paper.Interpolation.real_path

#print axioms WilliamsSSE.Paper.Tracking.integral
#print axioms WilliamsSSE.Paper.Tracking.applicable
#check WilliamsSSE.Paper.Tracking.integral
#check WilliamsSSE.Paper.Tracking.overhead
#check WilliamsSSE.Paper.Tracking.applicable

#print axioms WilliamsSSE.Paper.Forbidden.example_result
#print axioms WilliamsSSE.Paper.Forbidden.AtRoot.unscaled
#print axioms WilliamsSSE.Paper.Forbidden.integral_source
#check WilliamsSSE.Paper.Forbidden.example_result
#check WilliamsSSE.Paper.Forbidden.cut
#check WilliamsSSE.Paper.Forbidden.all
#check WilliamsSSE.Paper.Forbidden.denominator
#check WilliamsSSE.Paper.Forbidden.error_formula
#check WilliamsSSE.Paper.Forbidden.first_return
#check WilliamsSSE.Paper.Forbidden.second_return
#check WilliamsSSE.Paper.Forbidden.lead
#check WilliamsSSE.Paper.Forbidden.determinant
#check WilliamsSSE.Paper.Forbidden.row_inverse
#check WilliamsSSE.Paper.Forbidden.AtRoot.unscaled
#check WilliamsSSE.Paper.Forbidden.AtRoot.test
#check WilliamsSSE.Paper.Forbidden.AtRoot.sign
#check WilliamsSSE.Paper.Forbidden.block_eq
#check WilliamsSSE.Paper.Forbidden.reciprocal_prefix
#check WilliamsSSE.Paper.Forbidden.integral_source

#print axioms WilliamsSSE.Paper.Clearing.FilteredIso.lemma_sign
#print axioms WilliamsSSE.Paper.Clearing.intrinsic_of_lag
#check WilliamsSSE.Paper.Clearing.Base.image_at
#check WilliamsSSE.Paper.Clearing.Base.kernel_at
#check WilliamsSSE.Paper.Clearing.Base.rep
#check WilliamsSSE.Paper.Clearing.Rep.equal
#check WilliamsSSE.Paper.Clearing.group_iff
#check WilliamsSSE.Paper.Clearing.multipliers
#check WilliamsSSE.Paper.Clearing.plus_iff
#check WilliamsSSE.Paper.Clearing.Iso.clears
#check WilliamsSSE.Paper.Clearing.Reads.action
#check WilliamsSSE.Paper.Clearing.signed_criterion
#check WilliamsSSE.Paper.Clearing.FilteredIso.lemma_sign
#check WilliamsSSE.Paper.Clearing.intrinsic_of_lag

#print axioms WilliamsSSE.Paper.OrderLocalization.test
#print axioms WilliamsSSE.Paper.OrderLocalization.generators
#check WilliamsSSE.Paper.OrderLocalization.fractions
#check WilliamsSSE.Paper.OrderLocalization.mem_iff
#check WilliamsSSE.Paper.OrderLocalization.corresponds
#check WilliamsSSE.Paper.OrderLocalization.rational
#check WilliamsSSE.Paper.OrderLocalization.mismatch
#check WilliamsSSE.Paper.OrderLocalization.prepares
#check WilliamsSSE.Paper.OrderLocalization.input
#check WilliamsSSE.Paper.OrderLocalization.basis_for
#check WilliamsSSE.Paper.OrderLocalization.decision
#check WilliamsSSE.Paper.OrderLocalization.units
#check WilliamsSSE.Paper.OrderLocalization.full_data
#check WilliamsSSE.Paper.OrderLocalization.values
#check WilliamsSSE.Paper.OrderLocalization.code_spec
#check WilliamsSSE.Paper.OrderLocalization.generators

#print axioms WilliamsSSE.Paper.OrderLocalization.finite_spec
#print axioms WilliamsSSE.Paper.OrderLocalization.arbitrary
#check WilliamsSSE.Paper.OrderLocalization.lift_unit
#check WilliamsSSE.Paper.OrderLocalization.kernel
#check WilliamsSSE.Paper.OrderLocalization.AllImages
#check WilliamsSSE.Paper.OrderLocalization.together
#check WilliamsSSE.Paper.OrderLocalization.finiteCodes
#check WilliamsSSE.Paper.OrderLocalization.deviation_iff
#check WilliamsSSE.Paper.OrderLocalization.of_sample
#check WilliamsSSE.Paper.OrderLocalization.sample_unit
#check WilliamsSSE.Paper.OrderLocalization.section_of_basis
#check WilliamsSSE.Paper.OrderLocalization.clears_vec
#check WilliamsSSE.Paper.OrderLocalization.lift_code
#check WilliamsSSE.Paper.OrderLocalization.finite_spec
#check WilliamsSSE.Paper.OrderLocalization.result
#check WilliamsSSE.Paper.OrderLocalization.reduced_codes
#check WilliamsSSE.Paper.OrderLocalization.arbitrary

#print axioms WilliamsSSE.Paper.LatticeCharacter.stationary_additive
#print axioms WilliamsSSE.Paper.LatticeCharacter.stationary_independent
#check WilliamsSSE.Paper.LatticeCharacter.localized_comap
#check WilliamsSSE.Paper.LatticeCharacter.localized_map
#check WilliamsSSE.Paper.LatticeCharacter.stationary_stable
#check WilliamsSSE.Paper.LatticeCharacter.stationary_localizations
#check WilliamsSSE.Paper.LatticeCharacter.stationary_additive
#check WilliamsSSE.Paper.LatticeCharacter.stationary_independent

#print axioms WilliamsSSE.Paper.Named.decide_given
#print axioms WilliamsSSE.Paper.Named.decide_variable
#print axioms WilliamsSSE.Paper.Named.decide_fixed
#check WilliamsSSE.Paper.Named.spells_iff
#check WilliamsSSE.Paper.Named.least_exact
#check WilliamsSSE.Paper.Named.read_same
#check WilliamsSSE.Paper.Named.delayed_same
#check WilliamsSSE.Paper.Named.mapsWord_iff
#check WilliamsSSE.Paper.Named.all_tables
#check WilliamsSSE.Paper.Named.tablePrice_eq
#check WilliamsSSE.Paper.Named.computes_group
#check WilliamsSSE.Paper.Named.occurs_iff
#check WilliamsSSE.Paper.Named.fixed_matches
#check WilliamsSSE.Paper.Named.representable
#check WilliamsSSE.Paper.Named.any_word

#print axioms WilliamsSSE.Paper.Named.decide_columns
#check WilliamsSSE.Paper.Named.generators_iff
#check WilliamsSSE.Paper.Named.pull_back
#check WilliamsSSE.Paper.Named.advance
#check WilliamsSSE.Paper.Named.possible
#check WilliamsSSE.Paper.Named.forward_exists

#print axioms WilliamsSSE.Paper.Decoration.Binary.explicit_word
#check WilliamsSSE.Paper.Decoration.Binary.flips
#check WilliamsSSE.Paper.Decoration.Binary.identity_action
#check WilliamsSSE.Paper.Decoration.Binary.result_at
#check WilliamsSSE.Paper.Decoration.Binary.alternates
#check WilliamsSSE.Paper.Decoration.Binary.changes
#check WilliamsSSE.Paper.Decoration.Binary.restores

#print axioms WilliamsSSE.Paper.SelfAction.compute
#print axioms WilliamsSSE.Paper.SelfAction.orbit_count
#check WilliamsSSE.Paper.SelfAction.test_iff
#check WilliamsSSE.Paper.SelfAction.views_iff
#check WilliamsSSE.Paper.SelfAction.distinguish
#check WilliamsSSE.Paper.SelfAction.compress
#check WilliamsSSE.Paper.SelfAction.changed_base
#check WilliamsSSE.Paper.SelfAction.clear
#check WilliamsSSE.Paper.SelfAction.bounded
#check WilliamsSSE.Paper.SelfAction.boxed
#check WilliamsSSE.Paper.SelfAction.displays_iff
#check WilliamsSSE.Paper.SelfAction.covers_group
#check WilliamsSSE.Paper.SelfAction.cutoff_prim
#check WilliamsSSE.Paper.SelfAction.cert_semi
#check WilliamsSSE.Paper.SelfAction.correct
#check WilliamsSSE.Paper.SelfAction.orbit_iff

#print axioms WilliamsSSE.Paper.AffineLabels.affine_table
#check WilliamsSSE.Paper.AffineLabels.translates
#check WilliamsSSE.Paper.AffineLabels.chart_preserves
#check WilliamsSSE.Paper.AffineLabels.primitive_preserves
#check WilliamsSSE.Paper.AffineLabels.common_period
#check WilliamsSSE.Paper.AffineLabels.align
#check WilliamsSSE.Paper.AffineLabels.phase_pre
#check WilliamsSSE.Paper.AffineLabels.return_preserves
#check WilliamsSSE.Paper.AffineLabels.component_preserves
#check WilliamsSSE.Paper.AffineLabels.restrict_pre
#check WilliamsSSE.Paper.AffineLabels.product_preserves
#check WilliamsSSE.Paper.AffineLabels.natural
#check WilliamsSSE.Paper.AffineLabels.affine
#check WilliamsSSE.Paper.AffineLabels.affine_in_labels
#check WilliamsSSE.Paper.AffineLabels.compatible_affine
#check WilliamsSSE.Paper.AffineLabels.recover

#print axioms WilliamsSSE.Paper.Named.intrinsic_onto
#print axioms WilliamsSSE.Paper.Named.intrinsic_index
#check WilliamsSSE.Paper.Named.ordered_image
#check WilliamsSSE.Paper.Named.stabilizer_eq
#check WilliamsSSE.Paper.Named.primitive_index
#check WilliamsSSE.Paper.Named.orderedImage_iff

#print axioms WilliamsSSE.Paper.SplitIndex.formula
#print axioms WilliamsSSE.Paper.SplitIndex.renewal
#print axioms WilliamsSSE.Paper.SplitIndex.opposite
#check WilliamsSSE.Paper.SplitIndex.classes
#check WilliamsSSE.Paper.SplitIndex.word_iff
#check WilliamsSSE.Paper.SplitIndex.product
#check WilliamsSSE.Paper.SplitIndex.missing
#check WilliamsSSE.Paper.SplitIndex.factorial
#check WilliamsSSE.Paper.SplitIndex.holes_eq
#check WilliamsSSE.Paper.SplitIndex.formula
#check WilliamsSSE.Paper.SplitIndex.renewal
#check WilliamsSSE.Paper.SplitIndex.opposite

#print axioms WilliamsSSE.Paper.Theta.lcm_character
#print axioms WilliamsSSE.Paper.Theta.product_sum
#check WilliamsSSE.Paper.Theta.coefficientwise
#check WilliamsSSE.Paper.Theta.multiple
#check WilliamsSSE.Paper.Theta.lcm_zero
#check WilliamsSSE.Paper.Theta.lcm_character
#check WilliamsSSE.Paper.Theta.product_sum

#print axioms WilliamsSSE.Paper.Fast.Materialize.level_time
#print axioms WilliamsSSE.Paper.Fast.Materialize.bit_time
#print axioms WilliamsSSE.Paper.Fast.Materialize.Label.time
#print axioms WilliamsSSE.Paper.Fast.Materialize.Label.unique
#check WilliamsSSE.Paper.Fast.Materialize.Through.mul
#check WilliamsSSE.Paper.Fast.Materialize.Through.iterate
#check WilliamsSSE.Paper.Fast.Materialize.label_x
#check WilliamsSSE.Paper.Fast.Materialize.label_r
#check WilliamsSSE.Paper.Fast.Materialize.pair
#check WilliamsSSE.Paper.Fast.Materialize.triple
#check WilliamsSSE.Paper.Fast.Materialize.scalar_coeff
#check WilliamsSSE.Paper.Fast.Materialize.entry
#check WilliamsSSE.Paper.Fast.Materialize.representative_read
#check WilliamsSSE.Paper.Fast.Materialize.construct
#check WilliamsSSE.Paper.Fast.Materialize.input_injective
#check WilliamsSSE.Paper.Fast.Materialize.bit_bounds
#check WilliamsSSE.Paper.Fast.Materialize.level_time
#check WilliamsSSE.Paper.Fast.Materialize.bit_time
#check WilliamsSSE.Paper.Fast.Materialize.Label.read
#check WilliamsSSE.Paper.Fast.Materialize.Label.time
#check WilliamsSSE.Paper.Fast.Materialize.Label.specification
#check WilliamsSSE.Paper.Fast.Materialize.Label.unique

#print axioms WilliamsSSE.Paper.Factorial.euler
#print axioms WilliamsSSE.Paper.Factorial.zero_triple
#check WilliamsSSE.Paper.Factorial.polynomial_code
#check WilliamsSSE.Paper.Factorial.euler
#check WilliamsSSE.Paper.Factorial.zero_pair
#check WilliamsSSE.Paper.Factorial.zero_triple

#print axioms WilliamsSSE.Paper.SmallGraphs.height_ten
#print axioms WilliamsSSE.Paper.SmallGraphs.third_quotient
#print axioms WilliamsSSE.Paper.SmallGraphs.nine_size
#check WilliamsSSE.Paper.SmallGraphs.height_nine
#check WilliamsSSE.Paper.SmallGraphs.height_ten
#check WilliamsSSE.Paper.SmallGraphs.reverse_words
#check WilliamsSSE.Paper.SmallGraphs.cycles
#check WilliamsSSE.Paper.SmallGraphs.third_quotient
#check WilliamsSSE.Paper.SmallGraphs.short_nine
#check WilliamsSSE.Paper.SmallGraphs.nine_size

#print axioms WilliamsSSE.Paper.Forms.IntegralAction.decide
#print axioms WilliamsSSE.Paper.Forms.IntegralAction.returns
#print axioms WilliamsSSE.Paper.Forms.IntegralAction.generators
#print axioms WilliamsSSE.Paper.Forms.IntegralAction.finite_family
#check WilliamsSSE.Paper.Forms.IntegralAction.products
#check WilliamsSSE.Paper.Forms.IntegralAction.extend_mul
#check WilliamsSSE.Paper.Forms.IntegralAction.lift_at
#check WilliamsSSE.Paper.Forms.IntegralAction.action_covered
#check WilliamsSSE.Paper.Forms.IntegralAction.uniform
#check WilliamsSSE.Paper.Forms.IntegralAction.input
#check WilliamsSSE.Paper.Forms.IntegralAction.pairs
#check WilliamsSSE.Paper.Forms.IntegralAction.classification
#check WilliamsSSE.Paper.Forms.IntegralAction.decide
#check WilliamsSSE.Paper.Forms.IntegralAction.returns
#check WilliamsSSE.Paper.Forms.IntegralAction.generators
#check WilliamsSSE.Paper.Forms.IntegralAction.finite_family

#print axioms WilliamsSSE.Paper.Forward.comparison
#print axioms WilliamsSSE.Paper.Forward.realization
#print axioms WilliamsSSE.Paper.Forward.endpoint_word
#print axioms WilliamsSSE.Paper.Forward.pivot_exact
#print axioms WilliamsSSE.Paper.Forward.primitive
#print axioms WilliamsSSE.Paper.Forward.forced_zero
#check WilliamsSSE.Paper.Forward.WordValue
#check WilliamsSSE.Paper.Forward.signed
#check WilliamsSSE.Paper.Forward.symbols
#check WilliamsSSE.Paper.Forward.basis
#check WilliamsSSE.Paper.Forward.delta
#check WilliamsSSE.Paper.Forward.inverse
#check WilliamsSSE.Paper.Forward.comparison
#check WilliamsSSE.Paper.Forward.modulo
#check WilliamsSSE.Paper.Forward.change
#check WilliamsSSE.Paper.Forward.compose
#check WilliamsSSE.Paper.Forward.realization
#check WilliamsSSE.Paper.Forward.endpoint
#check WilliamsSSE.Paper.Forward.endpoint_word
#check WilliamsSSE.Paper.Forward.aligned
#check WilliamsSSE.Paper.Forward.one_step
#check WilliamsSSE.Paper.Forward.vertex
#check WilliamsSSE.Paper.Forward.vertexPair_eq
#check WilliamsSSE.Paper.Forward.comparison_path
#check WilliamsSSE.Paper.Forward.pivot
#check WilliamsSSE.Paper.Forward.pivot_symbol
#check WilliamsSSE.Paper.Forward.prescribed_inverse
#check WilliamsSSE.Paper.Forward.pivot_exact
#check WilliamsSSE.Paper.Forward.primitive
#check WilliamsSSE.Paper.Forward.signed_integral
#check WilliamsSSE.Paper.Forward.decorated
#check WilliamsSSE.Paper.Forward.spin_add
#check WilliamsSSE.Paper.Forward.spin_value
#check WilliamsSSE.Paper.Forward.spin_card
#check WilliamsSSE.Paper.Forward.forced_zero
#check WilliamsSSE.Paper.Forward.spin_character

#print axioms WilliamsSSE.Paper.Central.Criteria.rank_formula
#print axioms WilliamsSSE.Paper.Central.Criteria.sample_basis
#check WilliamsSSE.Paper.Central.Criteria.torsion
#check WilliamsSSE.Paper.Central.Criteria.adjust_neg
#check WilliamsSSE.Paper.Central.Criteria.sign_survives
#check WilliamsSSE.Paper.Central.Criteria.split_onto
#check WilliamsSSE.Paper.Central.Criteria.split_kernel
#check WilliamsSSE.Paper.Central.Criteria.rank_formula
#check WilliamsSSE.Paper.Central.Criteria.unit_basis
#check WilliamsSSE.Paper.Central.Criteria.sample_basis
#check WilliamsSSE.Paper.Central.Criteria.ordered_free
#check WilliamsSSE.Paper.Central.Criteria.rank_ordered
#check WilliamsSSE.Paper.Central.Criteria.rank_signed

#print axioms WilliamsSSE.Paper.Central.Model5.sign_needed
#check WilliamsSSE.Paper.Central.Model5.residue_basis
#check WilliamsSSE.Paper.Central.Model7.residue_basis
#check WilliamsSSE.Paper.Central.Model5.ordered_rank
#check WilliamsSSE.Paper.Central.Model7.ordered_rank
#check WilliamsSSE.Paper.Central.Model5.cycles
#check WilliamsSSE.Paper.Central.Model7.cycles
#check WilliamsSSE.Paper.Central.Model5.short
#check WilliamsSSE.Paper.Central.Model7.short
#check WilliamsSSE.Paper.Central.Model5.sign_needed

#print axioms WilliamsSSE.Paper.LowPeriods.Arithmetic.total
#print axioms WilliamsSSE.Paper.LowPeriods.Arithmetic.coordinate
#check WilliamsSSE.Paper.LowPeriods.Arithmetic.all_tails
#check WilliamsSSE.Paper.LowPeriods.Arithmetic.table_cost
#check WilliamsSSE.Paper.LowPeriods.Arithmetic.first_cost
#check WilliamsSSE.Paper.LowPeriods.Arithmetic.rest_cost
#check WilliamsSSE.Paper.LowPeriods.Arithmetic.charges_le
#check WilliamsSSE.Paper.LowPeriods.Arithmetic.prepared
#check WilliamsSSE.Paper.LowPeriods.Arithmetic.total
#check WilliamsSSE.Paper.LowPeriods.Arithmetic.coordinate

#print axioms WilliamsSSE.Paper.Coefficients.exact_precision
#print axioms WilliamsSSE.Paper.Coefficients.arrow_formula
#print axioms WilliamsSSE.Paper.Coefficients.minimum
#print axioms WilliamsSSE.Paper.Coefficients.hbar_order
#check WilliamsSSE.Paper.Coefficients.coefficient_map
#check WilliamsSSE.Paper.Coefficients.divides_iff
#check WilliamsSSE.Paper.Coefficients.polynomial_iff
#check WilliamsSSE.Paper.Coefficients.exact_precision
#check WilliamsSSE.Paper.Coefficients.common_precision
#check WilliamsSSE.Paper.Coefficients.standard_symbols
#check WilliamsSSE.Paper.Coefficients.arrow_word
#check WilliamsSSE.Paper.Coefficients.arrow_formula
#check WilliamsSSE.Paper.Coefficients.arrow_iff
#check WilliamsSSE.Paper.Coefficients.hbar_symbol
#check WilliamsSSE.Paper.Coefficients.common_two
#check WilliamsSSE.Paper.Coefficients.minimum
#check WilliamsSSE.Paper.Coefficients.all_one
#check WilliamsSSE.Paper.Coefficients.reduced_here
#check WilliamsSSE.Paper.Coefficients.reduced_off
#check WilliamsSSE.Paper.Coefficients.hbar_order

#print axioms WilliamsSSE.Paper.Fast.Length.requested_bits
#print axioms WilliamsSSE.Paper.Fast.Length.report_bits
#print axioms WilliamsSSE.Paper.Fast.Length.zero_bits
#check WilliamsSSE.Paper.Fast.Length.orbit_low
#check WilliamsSSE.Paper.Fast.Length.triple_low
#check WilliamsSSE.Paper.Fast.Length.letter_low
#check WilliamsSSE.Paper.Fast.Length.packet_low
#check WilliamsSSE.Paper.Fast.Length.requested_bits
#check WilliamsSSE.Paper.Fast.Length.lag_bits
#check WilliamsSSE.Paper.Fast.Length.stationary_bits
#check WilliamsSSE.Paper.Fast.Length.report_bits
#check WilliamsSSE.Paper.Fast.Length.zero_bits

#print axioms WilliamsSSE.Paper.ImageBasis.rank_height
#print axioms WilliamsSSE.Paper.ImageBasis.bounded_literal
#print axioms WilliamsSSE.Paper.ImageBasis.list_size
#check WilliamsSSE.Paper.ImageBasis.in_box
#check WilliamsSSE.Paper.ImageBasis.rank_height
#check WilliamsSSE.Paper.ImageBasis.bounded_basis
#check WilliamsSSE.Paper.ImageBasis.input_small
#check WilliamsSSE.Paper.ImageBasis.word_polynomial
#check WilliamsSSE.Paper.ImageBasis.bounded_literal
#check WilliamsSSE.Paper.ImageBasis.Written.runs
#check WilliamsSSE.Paper.ImageBasis.Written.charged
#check WilliamsSSE.Paper.ImageBasis.Path.written
#check WilliamsSSE.Paper.ImageBasis.string_injective
#check WilliamsSSE.Paper.ImageBasis.string_size
#check WilliamsSSE.Paper.ImageBasis.charges_poly
#check WilliamsSSE.Paper.ImageBasis.list_size

#print axioms WilliamsSSE.Paper.Fast.Perron.primitive
#print axioms WilliamsSSE.Paper.Fast.Perron.sign_time
#check WilliamsSSE.Paper.Fast.Perron.positive
#check WilliamsSSE.Paper.Fast.Perron.sign
#check WilliamsSSE.Paper.Fast.Perron.sign_eq
#check WilliamsSSE.Paper.Fast.Perron.primitive
#check WilliamsSSE.Paper.Fast.Perron.by_bits
#check WilliamsSSE.Paper.Fast.Perron.sign_time

#print axioms WilliamsSSE.Paper.Prescription.early_label
#print axioms WilliamsSSE.Paper.Prescription.deletion_bound
#check WilliamsSSE.Paper.Prescription.label_decreases
#check WilliamsSSE.Paper.Prescription.full_label
#check WilliamsSSE.Paper.Prescription.early_label
#check WilliamsSSE.Paper.Prescription.class_level
#check WilliamsSSE.Paper.Prescription.one_query
#check WilliamsSSE.Paper.Prescription.representative_least
#check WilliamsSSE.Paper.Prescription.deletion_bound
#check WilliamsSSE.Paper.Prescription.phase_power

#print axioms WilliamsSSE.Paper.Fast.Witness.orbit
#print axioms WilliamsSSE.Paper.Fast.Witness.delay_lag
#print axioms WilliamsSSE.Paper.Fast.Witness.exponential
#check WilliamsSSE.Paper.Fast.Witness.orbit_at
#check WilliamsSSE.Paper.Fast.Witness.orbit
#check WilliamsSSE.Paper.Fast.Witness.cost
#check WilliamsSSE.Paper.Fast.Witness.dominated
#check WilliamsSSE.Paper.Fast.Witness.lag_at
#check WilliamsSSE.Paper.Fast.Witness.delay_lag
#check WilliamsSSE.Paper.Fast.Witness.shear_size
#check WilliamsSSE.Paper.Fast.Witness.shear_delays
#check WilliamsSSE.Paper.Fast.Witness.shear_lags
#check WilliamsSSE.Paper.Fast.Witness.exponential

#print axioms WilliamsSSE.Paper.Orbit.limits
#print axioms WilliamsSSE.Paper.Orbit.Input.phase_limit
#print axioms WilliamsSSE.Paper.Orbit.Controlled.past
#print axioms WilliamsSSE.Paper.Orbit.Controlled.divergent_time
#check WilliamsSSE.Paper.Orbit.PositiveLimit
#check WilliamsSSE.Paper.Orbit.Rising.positive_iff
#check WilliamsSSE.Paper.Orbit.Least.diverges
#check WilliamsSSE.Paper.Orbit.limits
#check WilliamsSSE.Paper.Orbit.inspect_limit
#check WilliamsSSE.Paper.Orbit.phase_limit
#check WilliamsSSE.Paper.Orbit.Input.phase_limit
#check WilliamsSSE.Paper.Orbit.Controlled.past
#check WilliamsSSE.Paper.Orbit.Controlled.stable_time
#check WilliamsSSE.Paper.Orbit.inverse_formula
#check WilliamsSSE.Paper.Orbit.Controlled.dense
#check WilliamsSSE.Paper.Orbit.Controlled.fill
#check WilliamsSSE.Paper.Orbit.Controlled.divergent_time

#print axioms WilliamsSSE.Paper.Words.Long.path_series
#print axioms WilliamsSSE.Paper.Words.Long.language_entropy
#print axioms WilliamsSSE.Paper.Words.Long.shifted_blocks
#print axioms WilliamsSSE.Paper.Words.produce_spec
#print axioms WilliamsSSE.Paper.Words.exact_pair
#check WilliamsSSE.Paper.Words.Long.row_coefficients
#check WilliamsSSE.Paper.Words.Long.loops
#check WilliamsSSE.Paper.Words.Long.path_series
#check WilliamsSSE.Paper.Words.Language.language_eq
#check WilliamsSSE.Paper.Words.Language.block_count
#check WilliamsSSE.Paper.Words.Language.entropy_zero
#check WilliamsSSE.Paper.Words.Long.language_entropy
#check WilliamsSSE.Paper.Words.Long.shifted_entries
#check WilliamsSSE.Paper.Words.Long.shifted_blocks
#check WilliamsSSE.Paper.Words.unique_pair
#check WilliamsSSE.Paper.Words.inspect_eq
#check WilliamsSSE.Paper.Words.represented
#check WilliamsSSE.Paper.Words.produce
#check WilliamsSSE.Paper.Words.produce_spec
#check WilliamsSSE.Paper.Words.exact_pair

#print axioms WilliamsSSE.Paper.Generators.halt
#print axioms WilliamsSSE.Paper.Generators.exact_sum
#print axioms WilliamsSSE.Paper.Generators.generates
#print axioms WilliamsSSE.Paper.Generators.minimal
#print axioms WilliamsSSE.Paper.Generators.all_solutions
#check WilliamsSSE.Paper.Generators.covers_iff
#check WilliamsSSE.Paper.Generators.comparable
#check WilliamsSSE.Paper.Generators.once
#check WilliamsSSE.Paper.Generators.halt
#check WilliamsSSE.Paper.Generators.complete_eq
#check WilliamsSSE.Paper.Generators.Generates.close
#check WilliamsSSE.Paper.Generators.exact_sum
#check WilliamsSSE.Paper.Generators.Exact.between
#check WilliamsSSE.Paper.Generators.one_row
#check WilliamsSSE.Paper.Generators.Generates.thin
#check WilliamsSSE.Paper.Generators.generate
#check WilliamsSSE.Paper.Generators.generates
#check WilliamsSSE.Paper.Generators.minimal
#check WilliamsSSE.Paper.Generators.all_solutions
#check WilliamsSSE.Paper.Generators.independent

#print axioms WilliamsSSE.Paper.Words.Delay.byMinor_bits
#print axioms WilliamsSSE.Paper.Fast.Witness.search_limit
#check WilliamsSSE.Paper.Pivot.sharp_minor
#check WilliamsSSE.Paper.Pivot.sharp_selected
#check WilliamsSSE.Paper.Words.Delay.range_iff
#check WilliamsSSE.Paper.Words.Delay.byMinor_iff
#check WilliamsSSE.Paper.Words.Delay.byMinor_bits
#check WilliamsSSE.Paper.Fast.Witness.search_limit

#print axioms WilliamsSSE.Paper.Words.essential_finite
#print axioms WilliamsSSE.Paper.Words.boundary_support
#print axioms WilliamsSSE.Paper.Words.Four.shortest
#check WilliamsSSE.Paper.Words.outer_sum
#check WilliamsSSE.Paper.Words.proper_iff
#check WilliamsSSE.Paper.Words.Proper.maximum
#check WilliamsSSE.Paper.Words.reducedAt
#check WilliamsSSE.Paper.Words.reduced_sound
#check WilliamsSSE.Paper.Words.reduced_complete
#check WilliamsSSE.Paper.Words.essential_iff
#check WilliamsSSE.Paper.Words.essential_finite
#check WilliamsSSE.Paper.Words.boundary_returns
#check WilliamsSSE.Paper.Words.boundary_support
#check WilliamsSSE.Paper.Words.Four.word
#check WilliamsSSE.Paper.Words.Four.pow_A
#check WilliamsSSE.Paper.Words.Four.word_pair
#check WilliamsSSE.Paper.Words.Four.example_valid
#check WilliamsSSE.Paper.Words.Four.minimal_length
#check WilliamsSSE.Paper.Words.Four.shortest

#print axioms WilliamsSSE.Paper.Machine.Bit.Explicit.majorant
#print axioms WilliamsSSE.Paper.Machine.Bit.Explicit.table_eq
#print axioms WilliamsSSE.Paper.Machine.Bit.Explicit.timing
#print axioms WilliamsSSE.Paper.Machine.Bit.Explicit.sse
#check WilliamsSSE.Paper.Machine.Bit.Explicit.exponent
#check WilliamsSSE.Paper.Machine.Bit.Explicit.polynomial
#check WilliamsSSE.Paper.Machine.Bit.Explicit.threshold
#check WilliamsSSE.Paper.Machine.Bit.Explicit.geometric
#check WilliamsSSE.Paper.Machine.Bit.Explicit.majorant
#check WilliamsSSE.Paper.Machine.Bit.Explicit.scan_budget
#check WilliamsSSE.Paper.Machine.Bit.Explicit.full_budget
#check WilliamsSSE.Paper.Machine.Bit.Explicit.Read.original
#check WilliamsSSE.Paper.Machine.Bit.Explicit.Read.size
#check WilliamsSSE.Paper.Machine.Bit.Explicit.Read.done
#check WilliamsSSE.Paper.Machine.Bit.Explicit.run_eq
#check WilliamsSSE.Paper.Machine.Bit.Explicit.table_eq
#check WilliamsSSE.Paper.Machine.Bit.Explicit.device
#check WilliamsSSE.Paper.Machine.Bit.Explicit.machine_track
#check WilliamsSSE.Paper.Machine.Bit.Explicit.read_path
#check WilliamsSSE.Paper.Machine.Bit.Explicit.stopped
#check WilliamsSSE.Paper.Machine.Bit.Explicit.restore_path
#check WilliamsSSE.Paper.Machine.Bit.Explicit.resume
#check WilliamsSSE.Paper.Machine.Bit.Explicit.cached
#check WilliamsSSE.Paper.Machine.Bit.Explicit.timing
#check WilliamsSSE.Paper.Machine.Bit.Explicit.sse

#print axioms WilliamsSSE.Paper.Machine.Bit.Tapes.simulation
#print axioms WilliamsSSE.Paper.Machine.Bit.Tapes.sse
#check WilliamsSSE.Paper.Machine.Bit.Tapes.enc_clear
#check WilliamsSSE.Paper.Machine.Bit.Tapes.enc_pop
#check WilliamsSSE.Paper.Machine.Bit.Tapes.exact_pos
#check WilliamsSSE.Paper.Machine.Bit.Tapes.stream_injective
#check WilliamsSSE.Paper.Machine.Bit.Tapes.test_tag
#check WilliamsSSE.Paper.Machine.Bit.Tapes.push_works
#check WilliamsSSE.Paper.Machine.Bit.Tapes.pop_works
#check WilliamsSSE.Paper.Machine.Bit.Tapes.action_correct
#check WilliamsSSE.Paper.Machine.Bit.Tapes.advance_all
#check WilliamsSSE.Paper.Machine.Bit.Tapes.copy_stream
#check WilliamsSSE.Paper.Machine.Bit.Tapes.simulation
#check WilliamsSSE.Paper.Machine.Bit.Tapes.input_size
#check WilliamsSSE.Paper.Machine.Bit.Tapes.overhead
#check WilliamsSSE.Paper.Machine.Bit.Tapes.sse

#print axioms WilliamsSSE.Paper.Minors.prefix_index
#check WilliamsSSE.Paper.Minors.basis_index
#check WilliamsSSE.Paper.Minors.rows_scalar
#check WilliamsSSE.Paper.Minors.rows_gcd
#check WilliamsSSE.Paper.Minors.prefix_index

#print axioms WilliamsSSE.Paper.PhaseOrder.route_iff
#print axioms WilliamsSSE.Paper.PhaseOrder.period_spec
#print axioms WilliamsSSE.Paper.PhaseOrder.short_test
#check WilliamsSSE.Paper.PhaseOrder.Difference.gcd
#check WilliamsSSE.Paper.PhaseOrder.padded
#check WilliamsSSE.Paper.PhaseOrder.route_iff
#check WilliamsSSE.Paper.PhaseOrder.phase_order
#check WilliamsSSE.Paper.PhaseOrder.small_return
#check WilliamsSSE.Paper.PhaseOrder.period_spec
#check WilliamsSSE.Paper.PhaseOrder.period_le
#check WilliamsSSE.Paper.PhaseOrder.bound
#check WilliamsSSE.Paper.PhaseOrder.short_test

#print axioms WilliamsSSE.Paper.PhaseOrder.decision
#print axioms WilliamsSSE.Paper.StableOrder.Projection.power_formulas
#print axioms WilliamsSSE.Paper.Corner.Observation.real_combinations
#print axioms WilliamsSSE.Paper.Corner.small_factors
#print axioms WilliamsSSE.Paper.ShortLag.numerical_bound
#print axioms WilliamsSSE.Paper.ShortLag.binary_lag
#print axioms SSEID.Circuit.Encoding.bit_iff
#print axioms SSEID.Circuit.Encoding.result
#print axioms SSEID.Circuit.Privacy.identification_auxiliary
#print axioms SSEID.Circuit.Encoding.independent_fields
#print axioms SSEID.Circuit.Privacy.simultaneous
#print axioms WilliamsSSE.Paper.Conjugacy.classification
#print axioms WilliamsSSE.Paper.Conjugacy.computable_conjugacy
#print axioms WilliamsSSE.Paper.Conjugacy.conjugacy_machine
#print axioms WilliamsSSE.Paper.main_results
#check WilliamsSSE.Paper.PhaseOrder.divides_all
#check WilliamsSSE.Paper.PhaseOrder.access_period
#check WilliamsSSE.Paper.PhaseOrder.access_gcd
#check WilliamsSSE.Paper.PhaseOrder.decision
#check WilliamsSSE.Paper.Clearing.Supports.principal
#check WilliamsSSE.Paper.StableOrder.integral_models
#check WilliamsSSE.Paper.StableOrder.image_table
#check WilliamsSSE.Paper.StableOrder.logicalBits_polynomial
#check WilliamsSSE.Paper.StableOrder.Projection.polynomial
#check WilliamsSSE.Paper.StableOrder.Projection.polynomial_inverse
#check WilliamsSSE.Paper.StableOrder.RangeAt.inverse_right
#check WilliamsSSE.Paper.StableOrder.Projection.power_formulas
#check WilliamsSSE.Paper.Corner.Observation.real_combinations
#check WilliamsSSE.Paper.Corner.Mixture
#check WilliamsSSE.Paper.Corner.Blend.finite
#check WilliamsSSE.Paper.Corner.close_integral
#check WilliamsSSE.Paper.Corner.integral_fix
#check WilliamsSSE.Paper.Corner.Box.atom
#check WilliamsSSE.Paper.Corner.atom_bits
#check WilliamsSSE.Paper.Corner.Rounded.atoms
#check WilliamsSSE.Paper.Corner.small_factors
#check WilliamsSSE.Paper.ShortLag.Majorant.Upper
#check WilliamsSSE.Paper.ShortLag.Majorant.plus
#check WilliamsSSE.Paper.ShortLag.Majorant.times
#check WilliamsSSE.Paper.ShortLag.Majorant.predecessor
#check WilliamsSSE.Paper.ShortLag.Majorant.shortLag_polynomial
#check WilliamsSSE.Paper.ShortLag.coefficient_bound
#check WilliamsSSE.Paper.ShortLag.Numerics.rowE_value
#check WilliamsSSE.Paper.ShortLag.Numerics.covers
#check WilliamsSSE.Paper.ShortLag.numerical_bound
#check WilliamsSSE.Paper.ShortLag.numerical
#check WilliamsSSE.Paper.ShortLag.binary_bound
#check WilliamsSSE.Paper.ShortLag.binary_lag
#check SSEID.Circuit.Privacy.statement_sse
#check SSEID.Circuit.Encoding.bits
#check SSEID.Circuit.Encoding.decodeWord
#check SSEID.Circuit.Encoding.bounded
#check SSEID.Circuit.Encoding.validBits
#check SSEID.Circuit.Encoding.issuedBits
#check SSEID.Circuit.Encoding.BitHypothesis
#check SSEID.Circuit.Encoding.issued_bits
#check SSEID.Circuit.Encoding.bit_iff
#check SSEID.Circuit.normalize_ok
#check SSEID.Circuit.HardSSE.answers
#check SSEID.Circuit.Encoding.Result
#check SSEID.Circuit.Encoding.result
#check SSEID.Circuit.Privacy.AuxiliaryPrivacy
#check SSEID.Circuit.Privacy.identification_auxiliary
#check SSEID.Circuit.Encoding.uniform_seed
#check SSEID.Circuit.Encoding.independent
#check SSEID.Circuit.Encoding.independent_fields
#check SSEID.Circuit.Encoding.correct
#check SSEID.Circuit.Encoding.key_size
#check SSEID.Circuit.Encoding.channel
#check SSEID.Circuit.Encoding.accepts
#check SSEID.Circuit.Encoding.completeness
#check SSEID.Circuit.Encoding.enrollment_complete
#check SSEID.Circuit.Privacy.TrueCase
#check SSEID.Circuit.Privacy.worst
#check SSEID.Circuit.Privacy.Cost
#check SSEID.Circuit.Privacy.simulate
#check SSEID.Circuit.Privacy.realView
#check SSEID.Circuit.Privacy.public_simulator
#check SSEID.Circuit.Privacy.advantage
#check SSEID.Circuit.Privacy.advantage_eq
#check SSEID.Circuit.Privacy.simultaneous
#check SSEID.Circuit.Privacy.inverse_powers
#check SSEID.Circuit.Encoding.randomBits
#check SSEID.Circuit.Encoding.uniform_draw
#check SSEID.Circuit.Encoding.packet_layout
#check SSEID.Circuit.Encoding.read_packet
#check SSEID.Circuit.Encoding.decode_size
#check SSEID.Circuit.Encoding.encode_size
#check SSEID.Circuit.Encoding.exchange_size
#check SSEID.Circuit.Encoding.verifier_size
#check WilliamsSSE.Paper.Conjugacy.Conjugate
#check WilliamsSSE.Paper.Conjugacy.topological_iff
#check WilliamsSSE.Paper.Conjugacy.edge_step
#check WilliamsSSE.Paper.Conjugacy.along
#check WilliamsSSE.Paper.Conjugacy.split_step
#check WilliamsSSE.Paper.Conjugacy.drop_forward
#check WilliamsSSE.Paper.Conjugacy.drop_inverse
#check WilliamsSSE.Paper.Conjugacy.reduce
#check WilliamsSSE.Paper.Conjugacy.trim
#check WilliamsSSE.Paper.Conjugacy.Full.pair
#check WilliamsSSE.Paper.Conjugacy.LocalPair.sse_full
#check WilliamsSSE.Paper.Conjugacy.BlockEquivalent.sse
#check WilliamsSSE.Paper.Conjugacy.classification
#check WilliamsSSE.Paper.Conjugacy.computable_conjugacy
#check WilliamsSSE.Paper.Conjugacy.conjugacy_machine
#check WilliamsSSE.Paper.main_results

#print axioms WilliamsSSE.Paper.Machine.Binary.Format.format_iff
#print axioms WilliamsSSE.Paper.Machine.Bit.Tapes.Language.all_strings
#print axioms WilliamsSSE.Paper.Machine.Bit.Tapes.Language.both_languages
#check WilliamsSSE.Paper.Machine.Binary.Format.Prefix.rebuild
#check WilliamsSSE.Paper.Machine.Binary.Format.MatrixOK.rebuild
#check WilliamsSSE.Paper.Machine.Binary.Format.pair_code
#check WilliamsSSE.Paper.Machine.Binary.Format.Valid.rebuild
#check WilliamsSSE.Paper.Machine.Binary.Format.format_iff
#check WilliamsSSE.Paper.Machine.Binary.Format.positive_iff
#check WilliamsSSE.Paper.Machine.Binary.Format.format_test
#check WilliamsSSE.Paper.Machine.Binary.Format.language
#check WilliamsSSE.Paper.Machine.Binary.Format.total_machine
#check WilliamsSSE.Paper.Machine.Bit.Tapes.Language.Yes
#check WilliamsSSE.Paper.Machine.Bit.Tapes.Language.from_bits
#check WilliamsSSE.Paper.Machine.Bit.Tapes.Language.numerical
#check WilliamsSSE.Paper.Machine.Bit.Tapes.Language.Bounded
#check WilliamsSSE.Paper.Machine.Bit.Tapes.Language.all_strings
#check WilliamsSSE.Paper.Machine.Bit.Tapes.Language.both_languages
#check WilliamsSSE.Paper.Machine.Binary.Format.counter_bits

#check WilliamsSSE.Paper.ShortLag.Numerics.Entry.Bounds
#check WilliamsSSE.Paper.ShortLag.Numerics.Entry.number
#check WilliamsSSE.Paper.ShortLag.Numerics.Entry.sum
#check WilliamsSSE.Paper.ShortLag.Numerics.Entry.product
#check WilliamsSSE.Paper.ShortLag.Numerics.Entry.raise
#check WilliamsSSE.Paper.ShortLag.Numerics.checkx
#check WilliamsSSE.Paper.ShortLag.Numerics.Charges.inverse_cost
#check WilliamsSSE.Paper.ShortLag.Numerics.Charges.solution_cost
#check WilliamsSSE.Paper.ShortLag.Numerics.Charges.coefficient
#check WilliamsSSE.Paper.ShortLag.Numerics.Charges.trimmed
#check WilliamsSSE.Paper.ShortLag.Numerics.Charges.minor
#check WilliamsSSE.Paper.ShortLag.Numerics.Charges.projection
#check WilliamsSSE.Paper.ShortLag.Numerics.Charges.basis
#check WilliamsSSE.Paper.ShortLag.Numerics.Charges.table
#check WilliamsSSE.Paper.ShortLag.Numerics.Charges.endpoints
#check WilliamsSSE.Paper.ShortLag.Numerics.checks
#check WilliamsSSE.Paper.ShortLag.Numerics.checkj
#check WilliamsSSE.Paper.ShortLag.Numerics.checkB
#check WilliamsSSE.Paper.ShortLag.Numerics.checka
#check WilliamsSSE.Paper.ShortLag.Numerics.checkp
#check WilliamsSSE.Paper.ShortLag.Numerics.checkb
#check WilliamsSSE.Paper.ShortLag.Numerics.bound_stableOrder_minorBits
#check WilliamsSSE.Paper.ShortLag.Numerics.bound_stableOrder_basisBits
#check WilliamsSSE.Paper.ShortLag.Numerics.bound_stableOrder_tableBits
#check WilliamsSSE.Paper.ShortLag.Numerics.bound_stableOrder_projectionBits
#check WilliamsSSE.Paper.ShortLag.Numerics.bound_stableOrder_readBits
#check WilliamsSSE.Paper.ShortLag.Numerics.Charges.kernel
#check WilliamsSSE.Paper.ShortLag.Numerics.Charges.section_cost
#check WilliamsSSE.Paper.ShortLag.Numerics.Charges.quotient_table
#check WilliamsSSE.Paper.ShortLag.Numerics.Charges.quotient_endpoints
#check WilliamsSSE.Paper.ShortLag.Numerics.checkr
#check WilliamsSSE.Paper.ShortLag.Numerics.checkv
#check WilliamsSSE.Paper.ShortLag.Numerics.checkl
#check WilliamsSSE.Paper.ShortLag.Numerics.checkm
#check WilliamsSSE.Paper.ShortLag.Numerics.checkc
#check WilliamsSSE.Paper.ShortLag.Numerics.checkd
#check WilliamsSSE.Paper.ShortLag.Numerics.checki
#check WilliamsSSE.Paper.ShortLag.Numerics.checkK
#check WilliamsSSE.Paper.ShortLag.Numerics.bound_stableOrder_sensorBits
#check WilliamsSSE.Paper.ShortLag.Numerics.bound_stableOrder_coverBits
#check WilliamsSSE.Paper.ShortLag.Numerics.bound_stableOrder_qTableBits
#check WilliamsSSE.Paper.ShortLag.Numerics.bound_stableOrder_imageBits_2
#check WilliamsSSE.Paper.ShortLag.Numerics.bound_comparisons_length
#check WilliamsSSE.Paper.ShortLag.Numerics.bound_sG_cutoffAt
#check WilliamsSSE.Paper.ShortLag.Numerics.bound_comparisons_degree
#check WilliamsSSE.Paper.ShortLag.Numerics.bound_comparisons_stateBits
#check WilliamsSSE.Paper.ShortLag.Numerics.Charges.cap_cost
#check WilliamsSSE.Paper.ShortLag.Numerics.Charges.step_cost
#check WilliamsSSE.Paper.ShortLag.Numerics.Charges.room_cost
#check WilliamsSSE.Paper.ShortLag.Numerics.Charges.limit
#check WilliamsSSE.Paper.ShortLag.Numerics.Charges.radius
#check WilliamsSSE.Paper.ShortLag.Numerics.Charges.box_cost
#check WilliamsSSE.Paper.ShortLag.Numerics.Charges.graph
#check WilliamsSSE.Paper.ShortLag.Numerics.checkL
#check WilliamsSSE.Paper.ShortLag.Numerics.checkw
#check WilliamsSSE.Paper.ShortLag.Numerics.checkW
#check WilliamsSSE.Paper.ShortLag.Numerics.checkg
#check WilliamsSSE.Paper.ShortLag.Numerics.checkZ
#check WilliamsSSE.Paper.ShortLag.Numerics.bound_corner_roomBits
#check WilliamsSSE.Paper.ShortLag.Numerics.bound_forms_limitBits
#check WilliamsSSE.Paper.ShortLag.Numerics.bound_local_transitionBits
#check WilliamsSSE.Paper.ShortLag.Numerics.bound_local_roomBits
#check WilliamsSSE.Paper.ShortLag.Numerics.bound_local_envelopeBits
#check WilliamsSSE.Paper.ShortLag.Numerics.bound_local_transitionBits_2
#check WilliamsSSE.Paper.ShortLag.Numerics.bound_local_totalBits
#check WilliamsSSE.Paper.ShortLag.Numerics.bound_corner_graphBits
#check WilliamsSSE.Paper.ShortLag.Numerics.bound_corner_allowance
#check WilliamsSSE.Paper.ShortLag.Numerics.Charges.kernel_size
#check WilliamsSSE.Paper.ShortLag.Numerics.Charges.budget
#check WilliamsSSE.Paper.ShortLag.Numerics.Charges.frame
#check WilliamsSSE.Paper.ShortLag.Numerics.Charges.lift
#check WilliamsSSE.Paper.ShortLag.Numerics.Charges.precision
#check WilliamsSSE.Paper.ShortLag.Numerics.checkD
#check WilliamsSSE.Paper.ShortLag.Numerics.checkf
#check WilliamsSSE.Paper.ShortLag.Numerics.checkh
#check WilliamsSSE.Paper.ShortLag.Numerics.checkq
#check WilliamsSSE.Paper.ShortLag.Numerics.checky
#check WilliamsSSE.Paper.ShortLag.Numerics.checkt
#check WilliamsSSE.Paper.ShortLag.Numerics.checkT
#check WilliamsSSE.Paper.ShortLag.Numerics.checkz
#check WilliamsSSE.Paper.ShortLag.Numerics.bound_frames_kernelBits
#check WilliamsSSE.Paper.ShortLag.Numerics.bound_frames_budget
#check WilliamsSSE.Paper.ShortLag.Numerics.bound_corner_frameBits
#check WilliamsSSE.Paper.ShortLag.Numerics.bound_corner_projectBits
#check WilliamsSSE.Paper.ShortLag.Numerics.bound_corner_layerBits
#check WilliamsSSE.Paper.ShortLag.Numerics.bound_corner_seriesBits
#check WilliamsSSE.Paper.ShortLag.Numerics.bound_corner_liftBits
#check WilliamsSSE.Paper.ShortLag.Numerics.bound_forms_tupleBits
#check WilliamsSSE.Paper.ShortLag.Numerics.bound_corner_pathBits
#check WilliamsSSE.Paper.ShortLag.Numerics.bound_corner_precisionBits
#check WilliamsSSE.Paper.ShortLag.Numerics.Charges.record_cost
#check WilliamsSSE.Paper.ShortLag.Numerics.Charges.spectrum_cost
#check WilliamsSSE.Paper.ShortLag.Numerics.Charges.data_cost
#check WilliamsSSE.Paper.ShortLag.Numerics.Charges.phase
#check WilliamsSSE.Paper.ShortLag.Numerics.Charges.parameters
#check WilliamsSSE.Paper.ShortLag.Numerics.Charges.linear_parameter
#check WilliamsSSE.Paper.ShortLag.Numerics.checkU
#check WilliamsSSE.Paper.ShortLag.Numerics.checkV
#check WilliamsSSE.Paper.ShortLag.Numerics.bound_orbit_width
#check WilliamsSSE.Paper.ShortLag.Numerics.bound_orbit_inputWidth
#check WilliamsSSE.Paper.ShortLag.Numerics.bound_orbit_recordBits
#check WilliamsSSE.Paper.ShortLag.Numerics.bound_orbit_specBits
#check WilliamsSSE.Paper.ShortLag.Numerics.bound_orbit_phaseBits
#check WilliamsSSE.Paper.ShortLag.Numerics.bound_orbit_parameter
#check WilliamsSSE.Paper.ShortLag.Numerics.bound_orbit_parameter_2
#check WilliamsSSE.Paper.ShortLag.Numerics.Charges.wait_time
#check WilliamsSSE.Paper.ShortLag.Numerics.Charges.stage
#check WilliamsSSE.Paper.ShortLag.Numerics.Charges.delay
#check WilliamsSSE.Paper.ShortLag.Numerics.Charges.approximation
#check WilliamsSSE.Paper.ShortLag.Numerics.Charges.lifted_factor
#check WilliamsSSE.Paper.ShortLag.Numerics.checkA
#check WilliamsSSE.Paper.ShortLag.Numerics.checkH
#check WilliamsSSE.Paper.ShortLag.Numerics.checkS
#check WilliamsSSE.Paper.ShortLag.Numerics.checkF
#check WilliamsSSE.Paper.ShortLag.Numerics.bound_orbit_waitingBits
#check WilliamsSSE.Paper.ShortLag.Numerics.bound_orbit_timeBits
#check WilliamsSSE.Paper.ShortLag.Numerics.bound_orbit_stageBits
#check WilliamsSSE.Paper.ShortLag.Numerics.bound_orbit_polynomial
#check WilliamsSSE.Paper.ShortLag.Numerics.bound_orbit_waitingBits_2
#check WilliamsSSE.Paper.ShortLag.Numerics.bound_orbit_timeBits_2
#check WilliamsSSE.Paper.ShortLag.Numerics.bound_orbit_stageBits_2
#check WilliamsSSE.Paper.ShortLag.Numerics.bound_orbit_polynomial_2
#check WilliamsSSE.Paper.ShortLag.Numerics.Charges.final_sum
#check WilliamsSSE.Paper.ShortLag.Numerics.checkJ
#check WilliamsSSE.Paper.ShortLag.Numerics.checkE
#check WilliamsSSE.Paper.ShortLag.Numerics.bound_corner_elapsedBits
#check WilliamsSSE.Paper.ShortLag.Numerics.bound_corner_durationBits
#check WilliamsSSE.Paper.ShortLag.Numerics.bound_corner_timeBits
#check WilliamsSSE.Paper.ShortLag.Numerics.bound_corner_costBits
#check WilliamsSSE.Paper.ShortLag.Numerics.bound_corner_seBits
#check WilliamsSSE.Paper.ShortLag.Numerics.bound_corner_lagBits
#check WilliamsSSE.Paper.ShortLag.Numerics.bound_stableOrder_logicalBits
#check WilliamsSSE.Paper.ShortLag.Numerics.bound_stableOrder_rawBits
#check WilliamsSSE.Paper.ShortLag.Numerics.bound_shortLag_liveBits
#check WilliamsSSE.Paper.ShortLag.Numerics.bound_shortLag_bits
#check WilliamsSSE.Paper.ShortLag.Numerics.bound_shortLag_polynomial
#check WilliamsSSE.Paper.ShortLag.Numerics.display
#check WilliamsSSE.Paper.ShortLag.Numerics.display_bound
#check WilliamsSSE.Paper.ShortLag.Numerics.rowJ_value

#print axioms WilliamsSSE.Paper.IntegralReduction.polynomial
#print axioms WilliamsSSE.Paper.Cycles.normal_form
#print axioms WilliamsSSE.Paper.Cycles.exchange_charge
#check WilliamsSSE.Paper.IntegralReduction.integer
#check WilliamsSSE.Paper.IntegralReduction.polynomial
#check WilliamsSSE.Paper.Cycles.normal_form
#check WilliamsSSE.Paper.Cycles.symbol_order
#check WilliamsSSE.Paper.Cycles.project_generator
#check WilliamsSSE.Paper.Cycles.rotation_charge
#check WilliamsSSE.Paper.Cycles.exchange_charge
#check WilliamsSSE.Paper.Cycles.top_coordinate
#check WilliamsSSE.Paper.Cycles.high_symbol

#print axioms WilliamsSSE.Paper.TriangleSymbol.auxiliary_index
#print axioms WilliamsSSE.Paper.CentralWord.calculation
#check WilliamsSSE.Paper.TriangleSymbol.auxiliary_index
#check WilliamsSSE.Paper.TriangleSymbol.opposite
#check WilliamsSSE.Paper.TriangleSymbol.corrections
#check WilliamsSSE.Paper.CentralWord.derives_iff
#check WilliamsSSE.Paper.CentralWord.calculation
#check WilliamsSSE.Paper.CentralWord.halts
#check WilliamsSSE.Paper.CentralWord.solver_computable
#check WilliamsSSE.Paper.CentralWord.selected
#check WilliamsSSE.Paper.CentralWord.computes
#check WilliamsSSE.Paper.CentralWord.rejects

#print axioms WilliamsSSE.Paper.Windows.incidence
#print axioms WilliamsSSE.Paper.Windows.alternating
#check WilliamsSSE.Paper.Windows.catalogue
#check WilliamsSSE.Paper.Windows.middle
#check WilliamsSSE.Paper.Windows.Pair.forward
#check WilliamsSSE.Paper.Windows.Pair.backward
#check WilliamsSSE.Paper.Windows.incidence
#check WilliamsSSE.Paper.Windows.alternating

#print axioms WilliamsSSE.Paper.Subdivision.comparison
#print axioms WilliamsSSE.Paper.Subdivision.restrict_both
#check WilliamsSSE.Paper.Subdivision.names
#check WilliamsSSE.Paper.Subdivision.parts
#check WilliamsSSE.Paper.Subdivision.Names.realizes
#check WilliamsSSE.Paper.Subdivision.separated
#check WilliamsSSE.Paper.Subdivision.comparison
#check WilliamsSSE.Paper.Subdivision.forward
#check WilliamsSSE.Paper.Subdivision.backward
#check WilliamsSSE.Paper.Subdivision.retained_products
#check WilliamsSSE.Paper.Subdivision.zero_incidence
#check WilliamsSSE.Paper.Subdivision.restrict_both

#print axioms WilliamsSSE.Paper.Series.banach
#print axioms WilliamsSSE.Paper.Series.analytic_matrix
#check WilliamsSSE.Paper.Series.member
#check WilliamsSSE.Paper.Series.isometry
#check WilliamsSSE.Paper.Series.size_iff
#check WilliamsSSE.Paper.Series.rowNorm_le
#check WilliamsSSE.Paper.Series.transpose
#check WilliamsSSE.Paper.Series.rowNorm_mul
#check WilliamsSSE.Paper.Series.matrix_iff
#check WilliamsSSE.Paper.Series.analytic_disk

#print axioms WilliamsSSE.Paper.Normalization.paired_analytic
#print axioms WilliamsSSE.Paper.Normalization.Chosen.uniform
#check WilliamsSSE.Paper.Normalization.loss_limit
#check WilliamsSSE.Paper.Normalization.Chosen.tail
#check WilliamsSSE.Paper.Normalization.Chosen.internal
#check WilliamsSSE.Paper.Normalization.Estimates

#print axioms WilliamsSSE.Paper.Words.checked_solver
#check WilliamsSSE.Paper.Words.Reads
#check WilliamsSSE.Paper.Words.products_iff
#check WilliamsSSE.Paper.Words.positive_lag
#check WilliamsSSE.Paper.Words.checked_products

#print axioms WilliamsSSE.Paper.Conjugacy.SFT.homeo
#print axioms WilliamsSSE.Paper.Conjugacy.SFT.computable_lists
#check WilliamsSSE.Paper.Conjugacy.SFT.Presentation
#check WilliamsSSE.Paper.Conjugacy.SFT.words
#check WilliamsSSE.Paper.Conjugacy.SFT.words_iff
#check WilliamsSSE.Paper.Conjugacy.SFT.unique
#check WilliamsSSE.Paper.Conjugacy.SFT.width_le
#check WilliamsSSE.Paper.Conjugacy.SFT.Legal
#check WilliamsSSE.Paper.Conjugacy.SFT.graph
#check WilliamsSSE.Paper.Conjugacy.SFT.encode
#check WilliamsSSE.Paper.Conjugacy.SFT.encode_shift
#check WilliamsSSE.Paper.Conjugacy.SFT.read
#check WilliamsSSE.Paper.Conjugacy.SFT.recover_block
#check WilliamsSSE.Paper.Conjugacy.SFT.blockEquiv
#check WilliamsSSE.Paper.Conjugacy.SFT.homeo
#check WilliamsSSE.Paper.Conjugacy.SFT.Equivalent
#check WilliamsSSE.Paper.Conjugacy.SFT.equivalent_iff
#check WilliamsSSE.Paper.Conjugacy.SFT.block_edges
#check WilliamsSSE.Paper.Conjugacy.SFT.words_prim
#check WilliamsSSE.Paper.Conjugacy.SFT.overlap_prim
#check WilliamsSSE.Paper.Conjugacy.SFT.incidence_effective
#check WilliamsSSE.Paper.Conjugacy.SFT.code_prim
#check WilliamsSSE.Paper.Conjugacy.SFT.decoded
#check WilliamsSSE.Paper.Conjugacy.SFT.classification_lists
#check WilliamsSSE.Paper.Conjugacy.SFT.computable_lists

#print axioms WilliamsSSE.Paper.Conjugacy.full_iff_least
#print axioms WilliamsSSE.Paper.Conjugacy.pivot_periodic
#print axioms WilliamsSSE.Paper.Conjugacy.decorated_realization
#check WilliamsSSE.Paper.Conjugacy.observed
#check WilliamsSSE.Paper.Conjugacy.periodicPath
#check WilliamsSSE.Paper.Conjugacy.periodic_turn
#check WilliamsSSE.Paper.Conjugacy.periodicEquiv
#check WilliamsSSE.Paper.Conjugacy.LeastPeriod
#check WilliamsSSE.Paper.Conjugacy.full_iff_least
#check WilliamsSSE.Paper.Conjugacy.exactEquiv
#check WilliamsSSE.Paper.Conjugacy.exact_rotation
#check WilliamsSSE.Paper.Conjugacy.labelling
#check WilliamsSSE.Paper.Conjugacy.pivotCode
#check WilliamsSSE.Paper.Conjugacy.pivot_periodic
#check WilliamsSSE.Paper.Conjugacy.ActsOnCycles
#check WilliamsSSE.Paper.Conjugacy.ActsOnCycles.compose
#check WilliamsSSE.Paper.Conjugacy.ActsOnCycles.inverse
#check WilliamsSSE.Paper.Conjugacy.raw_action
#check WilliamsSSE.Paper.Conjugacy.delayed_action
#check WilliamsSSE.Paper.Conjugacy.RealizesCycles
#check WilliamsSSE.Paper.Conjugacy.decorated_realization

#print axioms SSEID.Circuit.Encoding.certificate_length
#print axioms SSEID.Circuit.Encoding.checked_bits
#print axioms SSEID.Circuit.Encoding.certificate_products
#check SSEID.Circuit.Encoding.factorList
#check SSEID.Circuit.Encoding.factor_length
#check SSEID.Circuit.Encoding.factor_at
#check SSEID.Circuit.Encoding.first_letter
#check SSEID.Circuit.Encoding.links
#check SSEID.Circuit.Encoding.chain_iff
#check SSEID.Circuit.Encoding.decode_code
#check SSEID.Circuit.Encoding.endpointsCode
#check SSEID.Circuit.Encoding.certificate
#check SSEID.Circuit.Encoding.certificate_length
#check SSEID.Circuit.Encoding.checked_bits
#check SSEID.Circuit.Encoding.certificate_products

#print axioms WilliamsSSE.Paper.Machine.Bit.Tapes.Path.configurations
#print axioms WilliamsSSE.Paper.Machine.Bit.Explicit.tape_timing
#print axioms WilliamsSSE.Paper.Machine.Bit.Tapes.Language.encoded
#check WilliamsSSE.Paper.Machine.Bit.Tapes.Unwritten
#check WilliamsSSE.Paper.Machine.Bit.Tapes.Region
#check WilliamsSSE.Paper.Machine.Bit.Tapes.Region.advance
#check WilliamsSSE.Paper.Machine.Bit.Tapes.same_suffix
#check WilliamsSSE.Paper.Machine.Bit.Tapes.Record
#check WilliamsSSE.Paper.Machine.Bit.Tapes.record
#check WilliamsSSE.Paper.Machine.Bit.Tapes.record_injective
#check WilliamsSSE.Paper.Machine.Bit.Tapes.records
#check WilliamsSSE.Paper.Machine.Bit.Tapes.Path.frames
#check WilliamsSSE.Paper.Machine.Bit.Tapes.Path.endpoint
#check WilliamsSSE.Paper.Machine.Bit.Tapes.Path.configurations
#check WilliamsSSE.Paper.Machine.Bit.Tapes.Path.exponential
#check WilliamsSSE.Paper.Machine.Bit.Explicit.exponent_linear
#check WilliamsSSE.Paper.Machine.Bit.Explicit.short_tape
#check WilliamsSSE.Paper.Machine.Bit.Explicit.long_tape
#check WilliamsSSE.Paper.Machine.Bit.Explicit.tape_timing
#check WilliamsSSE.Paper.Machine.Bit.Tapes.Language.encoded

#print axioms WilliamsSSE.Paper.Stationary.onto_bijective
#print axioms WilliamsSSE.Paper.Stationary.presentation_time
#print axioms WilliamsSSE.Paper.Stationary.polynomial_iff
#print axioms WilliamsSSE.Paper.Stationary.rank_le
#print axioms WilliamsSSE.Paper.Stationary.shift_unit
#check WilliamsSSE.Paper.Stationary.D
#check WilliamsSSE.Paper.Stationary.atLevel
#check WilliamsSSE.Paper.Stationary.bond
#check WilliamsSSE.Paper.Stationary.cone
#check WilliamsSSE.Paper.Stationary.represent
#check WilliamsSSE.Paper.Stationary.raise_by
#check WilliamsSSE.Paper.Stationary.eventual
#check WilliamsSSE.Paper.Stationary.time
#check WilliamsSSE.Paper.Stationary.time_unit
#check WilliamsSSE.Paper.Stationary.torsion_free
#check WilliamsSSE.Paper.Stationary.Presentation
#check WilliamsSSE.Paper.Stationary.columnModel
#check WilliamsSSE.Paper.Stationary.sendColumn
#check WilliamsSSE.Paper.Stationary.send_raise
#check WilliamsSSE.Paper.Stationary.ontoPresentation
#check WilliamsSSE.Paper.Stationary.onto_level
#check WilliamsSSE.Paper.Stationary.onto_bijective
#check WilliamsSSE.Paper.Stationary.presentationEquiv
#check WilliamsSSE.Paper.Stationary.presentation_at
#check WilliamsSSE.Paper.Stationary.presentation_time
#check WilliamsSSE.Paper.Stationary.presentation_action
#check WilliamsSSE.Paper.Stationary.transfer_smul
#check WilliamsSSE.Paper.Stationary.polynomial_iff
#check WilliamsSSE.Paper.Stationary.rank_le
#check WilliamsSSE.Paper.Stationary.inverse_time
#check WilliamsSSE.Paper.Stationary.shift_unit

#print axioms WilliamsSSE.Paper.Stationary.stable_inj
#print axioms WilliamsSSE.Paper.Stationary.rationalMap_onto
#print axioms WilliamsSSE.Paper.Stationary.rationalEquiv
#print axioms WilliamsSSE.Paper.Stationary.rational_time
#print axioms WilliamsSSE.Paper.Stationary.StationaryIso.multiplicity
#check WilliamsSSE.Paper.Stationary.rationalClock
#check WilliamsSSE.Paper.Stationary.stableRange
#check WilliamsSSE.Paper.Stationary.projectStable
#check WilliamsSSE.Paper.Stationary.stable_at
#check WilliamsSSE.Paper.Stationary.clock_comm
#check WilliamsSSE.Paper.Stationary.restrict_inj
#check WilliamsSSE.Paper.Stationary.stableClock
#check WilliamsSSE.Paper.Stationary.clock_project
#check WilliamsSSE.Paper.Stationary.rationalVector
#check WilliamsSSE.Paper.Stationary.clock_power
#check WilliamsSSE.Paper.Stationary.slideBack
#check WilliamsSSE.Paper.Stationary.stableEmbedding
#check WilliamsSSE.Paper.Stationary.stable_level
#check WilliamsSSE.Paper.Stationary.stable_time
#check WilliamsSSE.Paper.Stationary.stable_inj
#check WilliamsSSE.Paper.Stationary.rational_clear
#check WilliamsSSE.Paper.Stationary.rationalMap_inj
#check WilliamsSSE.Paper.Stationary.rationalMap_onto
#check WilliamsSSE.Paper.Stationary.rationalEquiv
#check WilliamsSSE.Paper.Stationary.rational_tmul
#check WilliamsSSE.Paper.Stationary.rational_time
#check WilliamsSSE.Paper.Stationary.away_zero
#check WilliamsSSE.Paper.Stationary.spectrum_step
#check WilliamsSSE.Paper.Stationary.spectrum_chain
#check WilliamsSSE.Paper.Stationary.StationaryIso.multiplicity

#print axioms WilliamsSSE.Paper.Stationary.positive_pair
#print axioms WilliamsSSE.Paper.Stationary.PerronPair.cone_iff
#print axioms WilliamsSSE.Paper.Stationary.PerronPair.rate_eq
#print axioms WilliamsSSE.Paper.Stationary.primitive_sign
#check WilliamsSSE.Paper.Stationary.remainder
#check WilliamsSSE.Paper.Stationary.normalized
#check WilliamsSSE.Paper.Stationary.PerronPair
#check WilliamsSSE.Paper.Stationary.singleton_pair
#check WilliamsSSE.Paper.Stationary.positive_pair
#check WilliamsSSE.Paper.Stationary.PerronPair.left_power
#check WilliamsSSE.Paper.Stationary.PerronPair.scale
#check WilliamsSSE.Paper.Stationary.PerronPair.compatible
#check WilliamsSSE.Paper.Stationary.PerronPair.functional
#check WilliamsSSE.Paper.Stationary.PerronPair.eval_level
#check WilliamsSSE.Paper.Stationary.PerronPair.advance
#check WilliamsSSE.Paper.Stationary.PerronPair.column_limit
#check WilliamsSSE.Paper.Stationary.PerronPair.eventually_positive
#check WilliamsSSE.Paper.Stationary.PerronPair.positive_dot
#check WilliamsSSE.Paper.Stationary.PerronPair.cone_iff
#check WilliamsSSE.Paper.Stationary.samples
#check WilliamsSSE.Paper.Stationary.evaluate_samples
#check WilliamsSSE.Paper.Stationary.PerronPair.linear_limit
#check WilliamsSSE.Paper.Stationary.Scaled
#check WilliamsSSE.Paper.Stationary.Scaled.levels
#check WilliamsSSE.Paper.Stationary.Scaled.smaller
#check WilliamsSSE.Paper.Stationary.Scaled.leading
#check WilliamsSSE.Paper.Stationary.PerronPair.transport
#check WilliamsSSE.Paper.Stationary.PerronPair.rate_eq
#check WilliamsSSE.Paper.Stationary.PerronPair.multiplier
#check WilliamsSSE.Paper.Stationary.PerronPair.eval_map
#check WilliamsSSE.Paper.Stationary.PerronPair.multiplier_ne_zero
#check WilliamsSSE.Paper.Stationary.PerronPair.sign
#check WilliamsSSE.Paper.Stationary.primitive_sign

#print axioms WilliamsSSE.Paper.PeriodEstimate.trace_formula
#print axioms WilliamsSSE.Paper.PeriodEstimate.simple
#print axioms WilliamsSSE.Paper.PeriodEstimate.strict
#print axioms WilliamsSSE.Paper.PeriodEstimate.has_radius
#print axioms WilliamsSSE.Paper.PeriodEstimate.orbit_identity
#print axioms WilliamsSSE.Paper.PeriodEstimate.orbit_estimate
#check WilliamsSSE.Paper.PeriodEstimate.char_product
#check WilliamsSSE.Paper.PeriodEstimate.rank_one
#check WilliamsSSE.Paper.PeriodEstimate.char_delete
#check WilliamsSSE.Paper.PeriodEstimate.roots_delete
#check WilliamsSSE.Paper.PeriodEstimate.remove
#check WilliamsSSE.Paper.PeriodEstimate.component
#check WilliamsSSE.Paper.PeriodEstimate.trace_delete
#check WilliamsSSE.Paper.PeriodEstimate.nil_root
#check WilliamsSSE.Paper.PeriodEstimate.spectralSum
#check WilliamsSSE.Paper.PeriodEstimate.trace_formula
#check WilliamsSSE.Paper.PeriodEstimate.trace_bound
#check WilliamsSSE.Paper.PeriodEstimate.gap
#check WilliamsSSE.Paper.PeriodEstimate.residual_root
#check WilliamsSSE.Paper.PeriodEstimate.Dominant
#check WilliamsSSE.Paper.PeriodEstimate.Dominant.root_gap
#check WilliamsSSE.Paper.PeriodEstimate.Dominant.trace_split
#check WilliamsSSE.Paper.PeriodEstimate.Dominant.trace_error
#check WilliamsSSE.Paper.PeriodEstimate.projection
#check WilliamsSSE.Paper.PeriodEstimate.roots
#check WilliamsSSE.Paper.PeriodEstimate.tail_spectrum
#check WilliamsSSE.Paper.PeriodEstimate.simple
#check WilliamsSSE.Paper.PeriodEstimate.strict
#check WilliamsSSE.Paper.PeriodEstimate.Radius
#check WilliamsSSE.Paper.PeriodEstimate.has_radius
#check WilliamsSSE.Paper.PeriodEstimate.trace_cap
#check WilliamsSSE.Paper.PeriodEstimate.trace_estimate
#check WilliamsSSE.Paper.PeriodEstimate.orbitCount
#check WilliamsSSE.Paper.PeriodEstimate.excess
#check WilliamsSSE.Paper.PeriodEstimate.orbit_identity
#check WilliamsSSE.Paper.PeriodEstimate.divisor_card
#check WilliamsSSE.Paper.PeriodEstimate.excess_cap
#check WilliamsSSE.Paper.PeriodEstimate.error
#check WilliamsSSE.Paper.PeriodEstimate.half_power
#check WilliamsSSE.Paper.PeriodEstimate.geometric_error
#check WilliamsSSE.Paper.PeriodEstimate.orbit_estimate

#print axioms WilliamsSSE.Paper.PeriodEstimate.one_or_more
#print axioms WilliamsSSE.Paper.PeriodEstimate.two_tail
#print axioms WilliamsSSE.Paper.PeriodEstimate.tally_eq
#print axioms WilliamsSSE.Paper.PeriodEstimate.orbits_eq
#print axioms WilliamsSSE.Paper.PeriodEstimate.cutoff_iff
#print axioms WilliamsSSE.Paper.PeriodEstimate.least_cut
#print axioms WilliamsSSE.Paper.PeriodEstimate.return_example
#check WilliamsSSE.Paper.PeriodEstimate.mass_lower
#check WilliamsSSE.Paper.PeriodEstimate.excess_integer
#check WilliamsSSE.Paper.PeriodEstimate.growth_from
#check WilliamsSSE.Paper.PeriodEstimate.one_or_more
#check WilliamsSSE.Paper.PeriodEstimate.twiceCut
#check WilliamsSSE.Paper.PeriodEstimate.two_exp
#check WilliamsSSE.Paper.PeriodEstimate.two_or_more
#check WilliamsSSE.Paper.PeriodEstimate.two_tail
#check WilliamsSSE.Paper.PeriodEstimate.tally
#check WilliamsSSE.Paper.PeriodEstimate.tally_eq
#check WilliamsSSE.Paper.PeriodEstimate.orbits
#check WilliamsSSE.Paper.PeriodEstimate.orbits_eq
#check WilliamsSSE.Paper.PeriodEstimate.lastMissing
#check WilliamsSSE.Paper.PeriodEstimate.cutoff_iff
#check WilliamsSSE.Paper.PeriodEstimate.leastCut
#check WilliamsSSE.Paper.PeriodEstimate.least_cut
#check WilliamsSSE.Paper.PeriodEstimate.mixed
#check WilliamsSSE.Paper.PeriodEstimate.mixed_square
#check WilliamsSSE.Paper.PeriodEstimate.mixed_cube
#check WilliamsSSE.Paper.PeriodEstimate.mixed_six
#check WilliamsSSE.Paper.PeriodEstimate.mixed_count
#check WilliamsSSE.Paper.PeriodEstimate.return_example

#print axioms WilliamsSSE.Paper.Conjugacy.count_paths
#print axioms WilliamsSSE.Paper.Conjugacy.least_period_cut
#check WilliamsSSE.Paper.Conjugacy.count_paths
#check WilliamsSSE.Paper.Conjugacy.path_minimum
#check WilliamsSSE.Paper.Conjugacy.least_period_cut

#print axioms WilliamsSSE.Paper.Conjugacy.fixed_orbits
#check WilliamsSSE.Paper.Conjugacy.fixed_count
#check WilliamsSSE.Paper.Conjugacy.divisor_sum
#check WilliamsSSE.Paper.Conjugacy.fixed_orbits

#print axioms WilliamsSSE.Paper.Conjugacy.ShortMap.matchEquiv
#print axioms WilliamsSSE.Paper.Conjugacy.ShortMap.image
#print axioms WilliamsSSE.Paper.Conjugacy.prescribed_iff
#print axioms WilliamsSSE.Paper.Conjugacy.mixing_paths
#print axioms WilliamsSSE.Paper.Conjugacy.finite_cutoff
#check WilliamsSSE.Paper.Conjugacy.ShortPaths
#check WilliamsSSE.Paper.Conjugacy.includePhase
#check WilliamsSSE.Paper.Conjugacy.include_least
#check WilliamsSSE.Paper.Conjugacy.has_phase
#check WilliamsSSE.Paper.Conjugacy.assemblePhases
#check WilliamsSSE.Paper.Conjugacy.short_finite
#check WilliamsSSE.Paper.Conjugacy.ShortMap
#check WilliamsSSE.Paper.Conjugacy.ShortMap.least
#check WilliamsSSE.Paper.Conjugacy.ShortMap.tables
#check WilliamsSSE.Paper.Conjugacy.ShortMap.matchEquiv
#check WilliamsSSE.Paper.Conjugacy.ShortMap.tables_comp
#check WilliamsSSE.Paper.Conjugacy.ShortMap.tables_back
#check WilliamsSSE.Paper.Conjugacy.ShortMap.character
#check WilliamsSSE.Paper.Conjugacy.ShortMap.character_comp
#check WilliamsSSE.Paper.Conjugacy.ShortMap.character_inverse
#check WilliamsSSE.Paper.Conjugacy.ShortMap.image
#check WilliamsSSE.Paper.Conjugacy.Prescribed
#check WilliamsSSE.Paper.Conjugacy.prescribed_iff
#check WilliamsSSE.Paper.Conjugacy.prescribed_mixing
#check WilliamsSSE.Paper.Conjugacy.actual_count
#check WilliamsSSE.Paper.Conjugacy.all_later
#check WilliamsSSE.Paper.Conjugacy.short_card
#check WilliamsSSE.Paper.Conjugacy.mixing_paths
#check WilliamsSSE.Paper.Conjugacy.finite_cutoff

#print axioms WilliamsSSE.Paper.Conjugacy.prescribed_zero
#print axioms WilliamsSSE.Paper.Conjugacy.delta_transport
#print axioms WilliamsSSE.Paper.Conjugacy.identify_inverse
#print axioms WilliamsSSE.Paper.Conjugacy.omega_transport
#check WilliamsSSE.Paper.Conjugacy.delta_comp
#check WilliamsSSE.Paper.Conjugacy.prescribed_zero
#check WilliamsSSE.Paper.Conjugacy.delta_transport
#check WilliamsSSE.Paper.Conjugacy.identify
#check WilliamsSSE.Paper.Conjugacy.identify_mk
#check WilliamsSSE.Paper.Conjugacy.identify_inverse
#check WilliamsSSE.Paper.Conjugacy.omega_comp
#check WilliamsSSE.Paper.Conjugacy.omega_transport

#print axioms WilliamsSSE.Paper.Cuts.FiniteChart.tails
#print axioms WilliamsSSE.Paper.Cuts.FiniteChart.finite
#print axioms WilliamsSSE.Paper.Cuts.FiniteChart.inverse
#print axioms WilliamsSSE.Paper.Cuts.FiniteChart.return_series
#print axioms WilliamsSSE.Paper.Cuts.FiniteChart.cut_exact
#print axioms WilliamsSSE.Paper.Cuts.FiniteChart.existence_iff
#check WilliamsSSE.Paper.Cuts.FiniteChart.conv
#check WilliamsSSE.Paper.Cuts.FiniteChart.shift
#check WilliamsSSE.Paper.Cuts.FiniteChart.reflect
#check WilliamsSSE.Paper.Cuts.FiniteChart.enter
#check WilliamsSSE.Paper.Cuts.FiniteChart.leave
#check WilliamsSSE.Paper.Cuts.FiniteChart.expand
#check WilliamsSSE.Paper.Cuts.FiniteChart.enter_next
#check WilliamsSSE.Paper.Cuts.FiniteChart.leave_next
#check WilliamsSSE.Paper.Cuts.FiniteChart.leave_power
#check WilliamsSSE.Paper.Cuts.FiniteChart.factor
#check WilliamsSSE.Paper.Cuts.FiniteChart.tails
#check WilliamsSSE.Paper.Cuts.FiniteChart.finite
#check WilliamsSSE.Paper.Cuts.FiniteChart.atTime
#check WilliamsSSE.Paper.Cuts.FiniteChart.timed
#check WilliamsSSE.Paper.Cuts.FiniteChart.conv_single
#check WilliamsSSE.Paper.Cuts.FiniteChart.single_leave
#check WilliamsSSE.Paper.Cuts.FiniteChart.recover
#check WilliamsSSE.Paper.Cuts.FiniteChart.recover_enter
#check WilliamsSSE.Paper.Cuts.FiniteChart.recover_leave
#check WilliamsSSE.Paper.Cuts.FiniteChart.recover_return
#check WilliamsSSE.Paper.Cuts.FiniteChart.recover_all
#check WilliamsSSE.Paper.Cuts.FiniteChart.cut_series_inputs
#check WilliamsSSE.Paper.Cuts.FiniteChart.series
#check WilliamsSSE.Paper.Cuts.FiniteChart.delayed
#check WilliamsSSE.Paper.Cuts.FiniteChart.series_coeff
#check WilliamsSSE.Paper.Cuts.FiniteChart.delayed_coeff
#check WilliamsSSE.Paper.Cuts.FiniteChart.delayed_zero
#check WilliamsSSE.Paper.Cuts.FiniteChart.polynomial
#check WilliamsSSE.Paper.Cuts.FiniteChart.series_shift
#check WilliamsSSE.Paper.Cuts.FiniteChart.series_add
#check WilliamsSSE.Paper.Cuts.FiniteChart.series_conv
#check WilliamsSSE.Paper.Cuts.FiniteChart.internalStep
#check WilliamsSSE.Paper.Cuts.FiniteChart.resolvent
#check WilliamsSSE.Paper.Cuts.FiniteChart.constant_product
#check WilliamsSSE.Paper.Cuts.FiniteChart.series_equation
#check WilliamsSSE.Paper.Cuts.FiniteChart.inverse
#check WilliamsSSE.Paper.Cuts.FiniteChart.entrance_series
#check WilliamsSSE.Paper.Cuts.FiniteChart.exit_series
#check WilliamsSSE.Paper.Cuts.FiniteChart.return_series
#check WilliamsSSE.Paper.Cuts.FiniteChart.cut_exact
#check WilliamsSSE.Paper.Cuts.FiniteChart.Agrees
#check WilliamsSSE.Paper.Cuts.FiniteChart.transfer
#check WilliamsSSE.Paper.Cuts.FiniteChart.existence_iff

#print axioms WilliamsSSE.Paper.SplitIndex.ker_missing
#print axioms WilliamsSSE.Paper.SplitIndex.missing_divides
#print axioms WilliamsSSE.Paper.SplitIndex.product_divides
#print axioms WilliamsSSE.Paper.SplitIndex.classes_divide
#print axioms WilliamsSSE.Paper.SplitIndex.detects
#print axioms WilliamsSSE.Paper.SplitIndex.computed_product
#print axioms WilliamsSSE.Paper.SplitIndex.introduction
#check WilliamsSSE.Paper.SplitIndex.MissingGroup
#check WilliamsSSE.Paper.SplitIndex.projectMissing
#check WilliamsSSE.Paper.SplitIndex.missing_card
#check WilliamsSSE.Paper.SplitIndex.projection_onto
#check WilliamsSSE.Paper.SplitIndex.ker_missing
#check WilliamsSSE.Paper.SplitIndex.index_missing
#check WilliamsSSE.Paper.SplitIndex.missing_divides
#check WilliamsSSE.Paper.SplitIndex.factorial_divisible
#check WilliamsSSE.Paper.SplitIndex.product_divides
#check WilliamsSSE.Paper.SplitIndex.classes_divide
#check WilliamsSSE.Paper.SplitIndex.missingList
#check WilliamsSSE.Paper.SplitIndex.missingProduct
#check WilliamsSSE.Paper.SplitIndex.list_eq
#check WilliamsSSE.Paper.SplitIndex.detects
#check WilliamsSSE.Paper.SplitIndex.computed_product
#check WilliamsSSE.Paper.SplitIndex.large_nontrivial
#check WilliamsSSE.Paper.SplitIndex.introduction

#print axioms WilliamsSSE.Paper.BlockCuts.first
#print axioms WilliamsSSE.Paper.BlockCuts.second
#print axioms WilliamsSSE.Paper.BlockCuts.remove
#print axioms WilliamsSSE.Paper.BlockCuts.prefix_pair
#print axioms WilliamsSSE.Paper.BlockCuts.suffix_pair
#check WilliamsSSE.Paper.BlockCuts.transient
#check WilliamsSSE.Paper.BlockCuts.forward
#check WilliamsSSE.Paper.BlockCuts.reverse
#check WilliamsSSE.Paper.BlockCuts.first
#check WilliamsSSE.Paper.BlockCuts.second
#check WilliamsSSE.Paper.BlockCuts.remove
#check WilliamsSSE.Paper.BlockCuts.prefix_pair
#check WilliamsSSE.Paper.BlockCuts.suffix_pair
#check WilliamsSSE.Paper.BlockCuts.prefix_word
#check WilliamsSSE.Paper.BlockCuts.suffix_word

#print axioms WilliamsSSE.Paper.ReturnLabels.along_comp
#print axioms WilliamsSSE.Paper.ReturnLabels.value_comp
#print axioms WilliamsSSE.Paper.ReturnLabels.cocycle
#print axioms WilliamsSSE.Paper.ReturnLabels.pull_at
#print axioms WilliamsSSE.Paper.ReturnLabels.linear_part
#print axioms WilliamsSSE.Paper.ReturnLabels.translate_comp
#check WilliamsSSE.Paper.ReturnLabels.group_eq
#check WilliamsSSE.Paper.ReturnLabels.along
#check WilliamsSSE.Paper.ReturnLabels.along_mk
#check WilliamsSSE.Paper.ReturnLabels.along_comp
#check WilliamsSSE.Paper.ReturnLabels.value_comp
#check WilliamsSSE.Paper.ReturnLabels.Data
#check WilliamsSSE.Paper.ReturnLabels.Data.Label
#check WilliamsSSE.Paper.ReturnLabels.Matching
#check WilliamsSSE.Paper.ReturnLabels.Matching.next
#check WilliamsSSE.Paper.ReturnLabels.beta
#check WilliamsSSE.Paper.ReturnLabels.pull
#check WilliamsSSE.Paper.ReturnLabels.pull_at
#check WilliamsSSE.Paper.ReturnLabels.pull_comp
#check WilliamsSSE.Paper.ReturnLabels.cocycle
#check WilliamsSSE.Paper.ReturnLabels.translate
#check WilliamsSSE.Paper.ReturnLabels.linear_part
#check WilliamsSSE.Paper.ReturnLabels.translate_comp

#print axioms WilliamsSSE.Paper.SignGyration.sign_parity
#print axioms WilliamsSSE.Paper.SignGyration.sign_entry
#print axioms WilliamsSSE.Paper.SignGyration.total
#print axioms WilliamsSSE.Paper.SignGyration.formula
#print axioms WilliamsSSE.Paper.SignGyration.odd
#print axioms WilliamsSSE.Paper.SignGyration.composition
#print axioms WilliamsSSE.Paper.SignGyration.actual
#print axioms WilliamsSSE.Paper.SignGyration.image
#check WilliamsSSE.Paper.SignGyration.inversions
#check WilliamsSSE.Paper.SignGyration.parity
#check WilliamsSSE.Paper.SignGyration.counted
#check WilliamsSSE.Paper.SignGyration.twice
#check WilliamsSSE.Paper.SignGyration.sign_parity
#check WilliamsSSE.Paper.SignGyration.signAt
#check WilliamsSSE.Paper.SignGyration.signAt_succ
#check WilliamsSSE.Paper.SignGyration.is_bit
#check WilliamsSSE.Paper.SignGyration.term
#check WilliamsSSE.Paper.SignGyration.term_eq
#check WilliamsSSE.Paper.SignGyration.read
#check WilliamsSSE.Paper.SignGyration.sum_until
#check WilliamsSSE.Paper.SignGyration.late
#check WilliamsSSE.Paper.SignGyration.sign_entry
#check WilliamsSSE.Paper.SignGyration.bitSum
#check WilliamsSSE.Paper.SignGyration.odd_zero
#check WilliamsSSE.Paper.SignGyration.select
#check WilliamsSSE.Paper.SignGyration.total
#check WilliamsSSE.Paper.SignGyration.turns
#check WilliamsSSE.Paper.SignGyration.contribution
#check WilliamsSSE.Paper.SignGyration.formula
#check WilliamsSSE.Paper.SignGyration.odd
#check WilliamsSSE.Paper.SignGyration.coordinates
#check WilliamsSSE.Paper.SignGyration.tables_read
#check WilliamsSSE.Paper.SignGyration.composition
#check WilliamsSSE.Paper.SignGyration.negation
#check WilliamsSSE.Paper.SignGyration.actual
#check WilliamsSSE.Paper.SignGyration.image

#print axioms WilliamsSSE.Paper.PerronTest.inverse_iff
#print axioms WilliamsSSE.Paper.PerronTest.test_inverse
#check WilliamsSSE.Paper.PerronTest.inverse_solves
#check WilliamsSSE.Paper.PerronTest.inverse_positive
#check WilliamsSSE.Paper.PerronTest.inverse_iff
#check WilliamsSSE.Paper.PerronTest.test_inverse

#print axioms SSEID.Circuit.Encoding.issued_seed
#print axioms SSEID.Circuit.Encoding.enrollment_all
#check SSEID.Circuit.Encoding.Issued
#check SSEID.Circuit.Encoding.issued_seed
#check SSEID.Circuit.Encoding.enrollment_all

#print axioms WilliamsSSE.Paper.Machine.Term.primitive
#print axioms WilliamsSSE.Paper.Machine.Can.primitive
#check WilliamsSSE.Paper.Machine.Term.locality
#check WilliamsSSE.Paper.Machine.Term.nextRow_eq
#check WilliamsSSE.Paper.Machine.Term.primitive
#check WilliamsSSE.Paper.Machine.Can.primitive

#print axioms WilliamsSSE.Paper.EdgeCoordinate.primitive
#check WilliamsSSE.Paper.EdgeCoordinate.value
#check WilliamsSSE.Paper.EdgeCoordinate.primitive

#print axioms WilliamsSSE.Paper.CharacterAlgorithm.covers
#print axioms WilliamsSSE.Paper.CharacterAlgorithm.compute
#check WilliamsSSE.Paper.CharacterAlgorithm.Presentation
#check WilliamsSSE.Paper.CharacterAlgorithm.Valid
#check WilliamsSSE.Paper.CharacterAlgorithm.valid_prim
#check WilliamsSSE.Paper.CharacterAlgorithm.pack
#check WilliamsSSE.Paper.CharacterAlgorithm.pack_valid
#check WilliamsSSE.Paper.CharacterAlgorithm.covers
#check WilliamsSSE.Paper.CharacterAlgorithm.Candidate
#check WilliamsSSE.Paper.CharacterAlgorithm.enumerable
#check WilliamsSSE.Paper.CharacterAlgorithm.inhabited
#check WilliamsSSE.Paper.CharacterAlgorithm.chooseCandidate
#check WilliamsSSE.Paper.CharacterAlgorithm.project
#check WilliamsSSE.Paper.CharacterAlgorithm.projected
#check WilliamsSSE.Paper.CharacterAlgorithm.project_time
#check WilliamsSSE.Paper.CharacterAlgorithm.independent
#check WilliamsSSE.Paper.CharacterAlgorithm.correct
#check WilliamsSSE.Paper.CharacterAlgorithm.compute

#print axioms WilliamsSSE.Paper.CharacterAlgorithm.algorithm
#print axioms WilliamsSSE.Paper.CharacterAlgorithm.Returns.comparison
#print axioms WilliamsSSE.Paper.CharacterAlgorithm.Returns.class_formula
#check WilliamsSSE.Paper.CharacterAlgorithm.unpack
#check WilliamsSSE.Paper.CharacterAlgorithm.Returns
#check WilliamsSSE.Paper.CharacterAlgorithm.packed_result
#check WilliamsSSE.Paper.CharacterAlgorithm.algorithm
#check WilliamsSSE.Paper.CharacterAlgorithm.Returns.word
#check WilliamsSSE.Paper.CharacterAlgorithm.Returns.comparison
#check WilliamsSSE.Paper.CharacterAlgorithm.Returns.class_formula

#print axioms WilliamsSSE.Paper.CharacterAlgorithm.realization
#print axioms WilliamsSSE.Paper.CharacterAlgorithm.prescribed
#check WilliamsSSE.Paper.CharacterAlgorithm.covers
#check WilliamsSSE.Paper.CharacterAlgorithm.algorithm
#check WilliamsSSE.Paper.CharacterAlgorithm.Membership.primitive
#check WilliamsSSE.Paper.CharacterAlgorithm.Returns.zero
#check WilliamsSSE.Paper.CharacterAlgorithm.Returns.marked
#check WilliamsSSE.Paper.CharacterAlgorithm.stop_prim
#check WilliamsSSE.Paper.CharacterAlgorithm.ordinary_computable
#check WilliamsSSE.Paper.CharacterAlgorithm.realization
#check WilliamsSSE.Paper.CharacterAlgorithm.target
#check WilliamsSSE.Paper.CharacterAlgorithm.prescribed

#print axioms WilliamsSSE.Paper.Conjugacy.HigherBlock.recode
#print axioms WilliamsSSE.Paper.Conjugacy.HigherBlock.Expansion.phase
#print axioms WilliamsSSE.Paper.Conjugacy.HigherBlock.Recoding.independent
#check WilliamsSSE.Paper.Conjugacy.HigherBlock.Catalogue
#check WilliamsSSE.Paper.Conjugacy.HigherBlock.Catalogue.extend_covers
#check WilliamsSSE.Paper.Conjugacy.HigherBlock.Catalogue.extend_overlap
#check WilliamsSSE.Paper.Conjugacy.HigherBlock.Expansion
#check WilliamsSSE.Paper.Conjugacy.HigherBlock.Expansion.phase
#check WilliamsSSE.Paper.Conjugacy.HigherBlock.Expansion.forward
#check WilliamsSSE.Paper.Conjugacy.HigherBlock.Expansion.backward
#check WilliamsSSE.Paper.Conjugacy.HigherBlock.Recoding
#check WilliamsSSE.Paper.Conjugacy.HigherBlock.recode
#check WilliamsSSE.Paper.Conjugacy.HigherBlock.Recoding.delta
#check WilliamsSSE.Paper.Conjugacy.HigherBlock.Recoding.omega
#check WilliamsSSE.Paper.Conjugacy.HigherBlock.Recoding.independent
#check WilliamsSSE.Paper.Conjugacy.HigherBlock.Recoding.available

#print axioms WilliamsSSE.Paper.Normalization.paired_normalization
#print axioms WilliamsSSE.Paper.Normalization.Together.independent
#print axioms WilliamsSSE.Paper.Normalization.Together.root
#print axioms WilliamsSSE.Paper.Normalization.eventual_size
#check WilliamsSSE.Paper.Normalization.Together
#check WilliamsSSE.Paper.Normalization.at_stages
#check WilliamsSSE.Paper.Normalization.Normalizes
#check WilliamsSSE.Paper.Normalization.normalize
#check WilliamsSSE.Paper.Normalization.paired_normalization
#check WilliamsSSE.Paper.Normalization.Together.root
#check WilliamsSSE.Paper.Normalization.residue_scale
#check WilliamsSSE.Paper.Normalization.small_parameter
#check WilliamsSSE.Paper.Normalization.eventual_loss
#check WilliamsSSE.Paper.Normalization.eventual_size
#check WilliamsSSE.Paper.Normalization.Protected
#check WilliamsSSE.Paper.Normalization.Together.one_degree
#check WilliamsSSE.Paper.Normalization.Together.sites
#check WilliamsSSE.Paper.Normalization.extend_phases
#check WilliamsSSE.Paper.Normalization.Together.instructions
#check WilliamsSSE.Paper.Normalization.FreeAt
#check WilliamsSSE.Paper.Normalization.Together.independent

#print axioms WilliamsSSE.Paper.Cycles.rotation_at
#print axioms WilliamsSSE.Paper.Cycles.exchange_at
#print axioms WilliamsSSE.Paper.Cycles.both_displays
#check WilliamsSSE.Paper.Cycles.action_at
#check WilliamsSSE.Paper.Cycles.turn_bijective
#check WilliamsSSE.Paper.Cycles.rotation_at
#check WilliamsSSE.Paper.Cycles.exchange_at
#check WilliamsSSE.Paper.Cycles.padded_model
#check WilliamsSSE.Paper.Cycles.twice_stable
#check WilliamsSSE.Paper.Cycles.twice_det
#check WilliamsSSE.Paper.Cycles.exchange_display
#check WilliamsSSE.Paper.Cycles.rotation_display
#check WilliamsSSE.Paper.Cycles.both_displays

#print axioms WilliamsSSE.Paper.PresentationArrow.Arrow.unique
#print axioms WilliamsSSE.Paper.PresentationArrow.Arrow.independent
#print axioms WilliamsSSE.Paper.PresentationArrow.Arrow.direct
#print axioms WilliamsSSE.Paper.PresentationArrow.Arrow.transport
#print axioms WilliamsSSE.Paper.PresentationArrow.Arrow.additive
#check WilliamsSSE.Paper.PresentationArrow.Arrow
#check WilliamsSSE.Paper.PresentationArrow.Arrow.det_left
#check WilliamsSSE.Paper.PresentationArrow.Arrow.det_right
#check WilliamsSSE.Paper.PresentationArrow.Arrow.comp
#check WilliamsSSE.Paper.PresentationArrow.Arrow.back
#check WilliamsSSE.Paper.PresentationArrow.Arrow.descend
#check WilliamsSSE.Paper.PresentationArrow.Arrow.descent
#check WilliamsSSE.Paper.PresentationArrow.Arrow.iso
#check WilliamsSSE.Paper.PresentationArrow.Arrow.generator
#check WilliamsSSE.Paper.PresentationArrow.Arrow.iff_columns
#check WilliamsSSE.Paper.PresentationArrow.Frame
#check WilliamsSSE.Paper.PresentationArrow.Frame.Matches
#check WilliamsSSE.Paper.PresentationArrow.Arrow.central
#check WilliamsSSE.Paper.PresentationArrow.Arrow.charge
#check WilliamsSSE.Paper.PresentationArrow.Arrow.invariant
#check WilliamsSSE.Paper.PresentationArrow.Arrow.additive
#check WilliamsSSE.Paper.PresentationArrow.Arrow.common
#check WilliamsSSE.Paper.PresentationArrow.Arrow.transport
#check WilliamsSSE.Paper.PresentationArrow.Arrow.sum
#check WilliamsSSE.Paper.PresentationArrow.Arrow.together
#check WilliamsSSE.Paper.PresentationArrow.Arrow.direct
#check WilliamsSSE.Paper.PresentationArrow.Frame.Matches.same
#check WilliamsSSE.Paper.PresentationArrow.Frame.rebase
#check WilliamsSSE.Paper.PresentationArrow.Arrow.independent
#check WilliamsSSE.Paper.PresentationArrow.Arrow.comp_iso
#check WilliamsSSE.Paper.PresentationArrow.Arrow.back_iso
#check WilliamsSSE.Paper.PresentationArrow.Arrow.unique
#check WilliamsSSE.Paper.PresentationArrow.Arrow.at_identity

#print axioms WilliamsSSE.Paper.ShortEdges.PrivateGraph.common
#print axioms WilliamsSSE.Paper.ShortEdges.PrivateGraph.comparison
#print axioms WilliamsSSE.Paper.ShortEdges.PrivateGraph.matched
#print axioms WilliamsSSE.Paper.ShortEdges.PrivateGraph.decode
#print axioms WilliamsSSE.Paper.ShortEdges.PrivateGraph.short
#check WilliamsSSE.Paper.ShortEdges.PrivateGraph.Vertex
#check WilliamsSSE.Paper.ShortEdges.PrivateGraph.graph
#check WilliamsSSE.Paper.ShortEdges.PrivateGraph.weight
#check WilliamsSSE.Paper.ShortEdges.PrivateGraph.count
#check WilliamsSSE.Paper.ShortEdges.PrivateGraph.key
#check WilliamsSSE.Paper.ShortEdges.PrivateGraph.site
#check WilliamsSSE.Paper.ShortEdges.PrivateGraph.prev
#check WilliamsSSE.Paper.ShortEdges.PrivateGraph.label
#check WilliamsSSE.Paper.ShortEdges.PrivateGraph.Allowed
#check WilliamsSSE.Paper.ShortEdges.PrivateGraph.sound
#check WilliamsSSE.Paper.ShortEdges.PrivateGraph.realized
#check WilliamsSSE.Paper.ShortEdges.PrivateGraph.distinct
#check WilliamsSSE.Paper.ShortEdges.PrivateGraph.first
#check WilliamsSSE.Paper.ShortEdges.PrivateGraph.numbers
#check WilliamsSSE.Paper.ShortEdges.PrivateGraph.cover
#check WilliamsSSE.Paper.ShortEdges.PrivateGraph.name
#check WilliamsSSE.Paper.ShortEdges.PrivateGraph.literal
#check WilliamsSSE.Paper.ShortEdges.PrivateGraph.decode
#check WilliamsSSE.Paper.ShortEdges.PrivateGraph.short
#check WilliamsSSE.Paper.ShortEdges.PrivateGraph.injective_literal
#check WilliamsSSE.Paper.ShortEdges.PrivateGraph.Tracks
#check WilliamsSSE.Paper.ShortEdges.PrivateGraph.align
#check WilliamsSSE.Paper.ShortEdges.PrivateGraph.Matches
#check WilliamsSSE.Paper.ShortEdges.PrivateGraph.Matches.unique
#check WilliamsSSE.Paper.ShortEdges.PrivateGraph.matched
#check WilliamsSSE.Paper.ShortEdges.PrivateGraph.witness
#check WilliamsSSE.Paper.ShortEdges.PrivateGraph.comparison
#check WilliamsSSE.Paper.ShortEdges.PrivateGraph.Agree
#check WilliamsSSE.Paper.ShortEdges.PrivateGraph.agrees
#check WilliamsSSE.Paper.ShortEdges.PrivateGraph.common

#print axioms WilliamsSSE.Paper.ShortEdges.Cover.trace
#check WilliamsSSE.Paper.ShortEdges.Rows
#check WilliamsSSE.Paper.ShortEdges.Copies
#check WilliamsSSE.Paper.ShortEdges.pivot_name
#check WilliamsSSE.Paper.ShortEdges.Motion
#check WilliamsSSE.Paper.ShortEdges.Cover
#check WilliamsSSE.Paper.ShortEdges.Cover.descend
#check WilliamsSSE.Paper.ShortEdges.Cover.lift
#check WilliamsSSE.Paper.ShortEdges.Cover.trace
#check WilliamsSSE.Paper.ShortEdges.Lower.restore
#check WilliamsSSE.Paper.ShortEdges.Companion.project

#print axioms WilliamsSSE.Paper.PhaseColor.real_bound
#print axioms WilliamsSSE.Paper.PhaseColor.delay_polynomial
#check WilliamsSSE.Paper.PhaseColor.visible
#check WilliamsSSE.Paper.PhaseColor.PositiveRows
#check WilliamsSSE.Paper.PhaseColor.split_time
#check WilliamsSSE.Paper.PhaseColor.read_rows
#check WilliamsSSE.Paper.PhaseColor.Uniform
#check WilliamsSSE.Paper.PhaseColor.all_combinations
#check WilliamsSSE.Paper.PhaseColor.delayBits
#check WilliamsSSE.Paper.PhaseColor.delay_size
#check WilliamsSSE.Paper.PhaseColor.delay_polynomial
#check WilliamsSSE.Paper.PhaseColor.real_bound

#print axioms WilliamsSSE.Paper.Corner.preserve_point
#print axioms WilliamsSSE.Paper.Corner.piece_cost
#print axioms WilliamsSSE.Paper.Corner.summand_cost
#check WilliamsSSE.Paper.Corner.Pieces.list
#check WilliamsSSE.Paper.Corner.Pair.clears
#check WilliamsSSE.Paper.Corner.ConvexLoops
#check WilliamsSSE.Paper.Corner.Mixture.loops
#check WilliamsSSE.Paper.Corner.InCorner
#check WilliamsSSE.Paper.Corner.in_integral_corner
#check WilliamsSSE.Paper.Corner.pieceBits
#check WilliamsSSE.Paper.Corner.summandBits
#check WilliamsSSE.Paper.Corner.piece_cost
#check WilliamsSSE.Paper.Corner.summand_cost
#check WilliamsSSE.Paper.Corner.count_bits
#check WilliamsSSE.Paper.Corner.preserve_point

#print axioms WilliamsSSE.Paper.Machine.Bit.BoundedRun.primitive_algorithm
#print axioms WilliamsSSE.Paper.Machine.Bit.BoundedRun.primitive_decision
#check WilliamsSSE.Paper.Machine.Bit.BoundedRun.logarithm
#check WilliamsSSE.Paper.Machine.Bit.BoundedRun.digits_primitive
#check WilliamsSSE.Paper.Machine.Bit.BoundedRun.entries_eq
#check WilliamsSSE.Paper.Machine.Bit.BoundedRun.encode_eq
#check WilliamsSSE.Paper.Machine.Bit.BoundedRun.size_eq
#check WilliamsSSE.Paper.Machine.Bit.BoundedRun.input_primitive
#check WilliamsSSE.Paper.Machine.Bit.BoundedRun.bank_primitive
#check WilliamsSSE.Paper.Machine.Bit.BoundedRun.change_slot
#check WilliamsSSE.Paper.Machine.Bit.BoundedRun.gate
#check WilliamsSSE.Paper.Machine.Bit.BoundedRun.table
#check WilliamsSSE.Paper.Machine.Bit.BoundedRun.next
#check WilliamsSSE.Paper.Machine.Bit.BoundedRun.run
#check WilliamsSSE.Paper.Machine.Bit.BoundedRun.answer
#check WilliamsSSE.Paper.Machine.Bit.BoundedRun.evaluate
#check WilliamsSSE.Paper.Machine.Bit.BoundedRun.exact_run
#check WilliamsSSE.Paper.Machine.Bit.BoundedRun.limit
#check WilliamsSSE.Paper.Machine.Bit.BoundedRun.limit_primitive
#check WilliamsSSE.Paper.Machine.Bit.BoundedRun.primitive
#check WilliamsSSE.Paper.Machine.Bit.BoundedRun.realizes
#check WilliamsSSE.Paper.Machine.Bit.BoundedRun.primitive_algorithm
#check WilliamsSSE.Paper.Machine.Bit.BoundedRun.primitive_decision

#check WilliamsSSE.Paper.Machine.Bit.BoundedRun.primitive_decision

#print axioms WilliamsSSE.Paper.Machine.Bit.BoundedRun.primitive_edge_shifts
#check WilliamsSSE.Paper.Machine.Bit.BoundedRun.primitive_edge_shifts

#print axioms WilliamsSSE.Paper.Machine.Bit.BoundedRun.primitive_forbidden
#check WilliamsSSE.Paper.Machine.Bit.BoundedRun.primitive_forbidden

#print axioms SSEID.Protocol.Wire.Framed.order
#print axioms SSEID.Protocol.Wire.Framed.once
#print axioms SSEID.Protocol.Wire.Framed.discard
#print axioms SSEID.Protocol.Wire.Framed.review_image
#print axioms SSEID.Protocol.Wire.Framed.accepted_size
#print axioms SSEID.Protocol.Wire.Framed.next_equation
#print axioms SSEID.Protocol.Wire.Framed.executes_iff
#print axioms SSEID.Protocol.Wire.Framed.replay_channel
#print axioms SSEID.Protocol.Wire.Framed.replay_enrollment
#check SSEID.Protocol.Wire.Framed.write
#check SSEID.Protocol.Wire.Framed.parse
#check SSEID.Protocol.Wire.Framed.width
#check SSEID.Protocol.Wire.Framed.malformed
#check SSEID.Protocol.Wire.Framed.round_trip
#check SSEID.Protocol.Wire.Framed.parsed
#check SSEID.Protocol.Wire.Framed.Event
#check SSEID.Protocol.Wire.Framed.State
#check SSEID.Protocol.Wire.Framed.step
#check SSEID.Protocol.Wire.Framed.expected
#check SSEID.Protocol.Wire.Framed.order
#check SSEID.Protocol.Wire.Framed.missing
#check SSEID.Protocol.Wire.Framed.once
#check SSEID.Protocol.Wire.Framed.discard
#check SSEID.Protocol.Wire.Framed.closed_forever
#check SSEID.Protocol.Wire.Framed.screen
#check SSEID.Protocol.Wire.Framed.screened
#check SSEID.Protocol.Wire.Framed.packet
#check SSEID.Protocol.Wire.Framed.packet_iff
#check SSEID.Protocol.Wire.Framed.review
#check SSEID.Protocol.Wire.Framed.review_iff
#check SSEID.Protocol.Wire.Framed.review_image
#check SSEID.Protocol.Wire.Framed.accepted_size
#check SSEID.Protocol.Wire.Framed.length_exact
#check SSEID.Protocol.Wire.Framed.early_eq
#check SSEID.Protocol.Wire.Framed.next_equation
#check SSEID.Protocol.Wire.Framed.RunsRound
#check SSEID.Protocol.Wire.Framed.Executes
#check SSEID.Protocol.Wire.Framed.executes_iff
#check SSEID.Protocol.Wire.Framed.accept_run
#check SSEID.Protocol.Wire.Framed.replay_channel
#check SSEID.Protocol.Wire.Framed.replay_enrollment

#print axioms SSEID.Protocol.Wire.Framed.run_eq
#print axioms SSEID.Protocol.Wire.Framed.boundary
#print axioms SSEID.Protocol.Wire.Framed.simulate_eq
#print axioms SSEID.Protocol.Wire.Framed.simulation_gap
#print axioms SSEID.Protocol.Wire.Framed.privacy
#check SSEID.Protocol.Wire.Framed.Peer
#check SSEID.Protocol.Wire.Framed.Memory
#check SSEID.Protocol.Wire.Framed.setup
#check SSEID.Protocol.Wire.Framed.tick
#check SSEID.Protocol.Wire.Framed.read_out
#check SSEID.Protocol.Wire.Framed.plan
#check SSEID.Protocol.Wire.Framed.label_agrees
#check SSEID.Protocol.Wire.Framed.tick_eq
#check SSEID.Protocol.Wire.Framed.run
#check SSEID.Protocol.Wire.Framed.run_eq
#check SSEID.Protocol.Wire.Framed.run_law
#check SSEID.Protocol.Wire.Framed.sequential_gap
#check SSEID.Protocol.Wire.Framed.silent
#check SSEID.Protocol.Wire.Framed.clock
#check SSEID.Protocol.Wire.Framed.boundary
#check SSEID.Protocol.Wire.Framed.tryOne
#check SSEID.Protocol.Wire.Framed.retry_eq
#check SSEID.Protocol.Wire.Framed.simulate
#check SSEID.Protocol.Wire.Framed.simulate_eq
#check SSEID.Protocol.Wire.Framed.simulation_gap
#check SSEID.Protocol.Wire.Framed.Strategy
#check SSEID.Protocol.Wire.Framed.compiled
#check SSEID.Protocol.Wire.Framed.realOutput
#check SSEID.Protocol.Wire.Framed.simulatedOutput
#check SSEID.Protocol.Wire.Framed.real_output
#check SSEID.Protocol.Wire.Framed.simulated_output
#check SSEID.Protocol.Wire.Framed.privacy

#print axioms SSEID.Protocol.Wire.Framed.fresh_eq
#print axioms SSEID.Protocol.Wire.Framed.additive
#print axioms SSEID.Protocol.Wire.Framed.probability_eq
#print axioms SSEID.Protocol.Wire.Framed.active
#print axioms SSEID.Protocol.Wire.Framed.framed_identification
#check SSEID.Protocol.Wire.Framed.Claimant
#check SSEID.Protocol.Wire.Framed.typed
#check SSEID.Protocol.Wire.Framed.checkStep
#check SSEID.Protocol.Wire.Framed.check_eq
#check SSEID.Protocol.Wire.Framed.proceed_eq
#check SSEID.Protocol.Wire.Framed.fresh
#check SSEID.Protocol.Wire.Framed.fresh_eq
#check SSEID.Protocol.Wire.Framed.additive
#check SSEID.Protocol.Wire.Framed.Scenario
#check SSEID.Protocol.Wire.Framed.trialPlan
#check SSEID.Protocol.Wire.Framed.probability
#check SSEID.Protocol.Wire.Framed.probability_eq
#check SSEID.Protocol.Wire.Framed.active
#check SSEID.Protocol.Wire.Framed.framed_identification

#print axioms WilliamsSSE.Paper.Machine.Bit.BoundedRun.unpack_iff
#print axioms WilliamsSSE.Paper.Machine.Bit.BoundedRun.unique
#print axioms WilliamsSSE.Paper.Machine.Bit.BoundedRun.accept_primitive
#print axioms WilliamsSSE.Paper.Machine.Bit.BoundedRun.shifts_primitive
#print axioms WilliamsSSE.Paper.Machine.Bit.BoundedRun.agreement
#check WilliamsSSE.Paper.Machine.Bit.BoundedRun.valuation
#check WilliamsSSE.Paper.Machine.Bit.BoundedRun.width_primitive
#check WilliamsSSE.Paper.Machine.Bit.BoundedRun.drop_primitive
#check WilliamsSSE.Paper.Machine.Bit.BoundedRun.record
#check WilliamsSSE.Paper.Machine.Bit.BoundedRun.decode_record
#check WilliamsSSE.Paper.Machine.Bit.BoundedRun.records
#check WilliamsSSE.Paper.Machine.Bit.BoundedRun.readPair
#check WilliamsSSE.Paper.Machine.Bit.BoundedRun.read_code
#check WilliamsSSE.Paper.Machine.Bit.BoundedRun.Canonical
#check WilliamsSSE.Paper.Machine.Bit.BoundedRun.canonical_primitive
#check WilliamsSSE.Paper.Machine.Bit.BoundedRun.Canonical.rebuild
#check WilliamsSSE.Paper.Machine.Bit.BoundedRun.unpack
#check WilliamsSSE.Paper.Machine.Bit.BoundedRun.unpack_primitive
#check WilliamsSSE.Paper.Machine.Bit.BoundedRun.unpack_iff
#check WilliamsSSE.Paper.Machine.Bit.BoundedRun.unique
#check WilliamsSSE.Paper.Machine.Bit.BoundedRun.accept
#check WilliamsSSE.Paper.Machine.Bit.BoundedRun.accept_primitive
#check WilliamsSSE.Paper.Machine.Bit.BoundedRun.language_primitive
#check WilliamsSSE.Paper.Machine.Bit.BoundedRun.shifts_primitive
#check WilliamsSSE.Paper.Machine.Bit.BoundedRun.accept_code
#check WilliamsSSE.Paper.Machine.Bit.BoundedRun.agreement

#print axioms WilliamsSSE.Paper.Machine.Bit.BinaryChecker.parse_eq
#print axioms WilliamsSSE.Paper.Machine.Bit.BinaryChecker.check_iff
#print axioms WilliamsSSE.Paper.Machine.Bit.BinaryChecker.exists_iff
#print axioms WilliamsSSE.Paper.Machine.Bit.BinaryChecker.verified_language
#check WilliamsSSE.Paper.Machine.Bit.BinaryChecker.pack
#check WilliamsSSE.Paper.Machine.Bit.BinaryChecker.bits
#check WilliamsSSE.Paper.Machine.Bit.BinaryChecker.bits_eq
#check WilliamsSSE.Paper.Machine.Bit.BinaryChecker.step
#check WilliamsSSE.Paper.Machine.Bit.BinaryChecker.step_eq
#check WilliamsSSE.Paper.Machine.Bit.BinaryChecker.scan
#check WilliamsSSE.Paper.Machine.Bit.BinaryChecker.scan_eq
#check WilliamsSSE.Paper.Machine.Bit.BinaryChecker.matrix
#check WilliamsSSE.Paper.Machine.Bit.BinaryChecker.field_limit
#check WilliamsSSE.Paper.Machine.Bit.BinaryChecker.parse
#check WilliamsSSE.Paper.Machine.Bit.BinaryChecker.parse_code
#check WilliamsSSE.Paper.Machine.Bit.BinaryChecker.parse_eq
#check WilliamsSSE.Paper.Machine.Bit.BinaryChecker.primitive
#check WilliamsSSE.Paper.Machine.Bit.BinaryChecker.round_trip
#check WilliamsSSE.Paper.Machine.Bit.BinaryChecker.rejects
#check WilliamsSSE.Paper.Machine.Bit.BinaryChecker.check
#check WilliamsSSE.Paper.Machine.Bit.BinaryChecker.check_iff
#check WilliamsSSE.Paper.Machine.Bit.BinaryChecker.exists_iff
#check WilliamsSSE.Paper.Machine.Bit.BinaryChecker.conjugacy
#check WilliamsSSE.Paper.Machine.Bit.BinaryChecker.check_primitive
#check WilliamsSSE.Paper.Machine.Bit.BinaryChecker.verified_language

#print axioms WilliamsSSE.Paper.RegularTrace.left_inverse
#print axioms WilliamsSSE.Paper.RegularTrace.jacobson
#print axioms WilliamsSSE.Paper.RegularTrace.semisimple
#print axioms WilliamsSSE.Paper.RegularTrace.quotient_equations
#print axioms WilliamsSSE.Paper.RegularTrace.bounded_nil
#print axioms WilliamsSSE.Paper.RegularTrace.quotient_ring
#print axioms WilliamsSSE.Paper.RegularTrace.effective
#check WilliamsSSE.Paper.RegularTrace.left_inverse
#check WilliamsSSE.Paper.RegularTrace.stable_idempotent
#check WilliamsSSE.Paper.RegularTrace.in_radical
#check WilliamsSSE.Paper.RegularTrace.criterion
#check WilliamsSSE.Paper.RegularTrace.jacobson
#check WilliamsSSE.Paper.RegularTrace.semisimple
#check WilliamsSSE.Paper.RegularTrace.quotient_semisimple
#check WilliamsSSE.Paper.RegularTrace.weighted
#check WilliamsSSE.Paper.RegularTrace.localized
#check WilliamsSSE.Paper.RegularTrace.reduction_semisimple
#check WilliamsSSE.Paper.RegularTrace.row
#check WilliamsSSE.Paper.RegularTrace.mult
#check WilliamsSSE.Paper.RegularTrace.gram
#check WilliamsSSE.Paper.RegularTrace.mult_eq
#check WilliamsSSE.Paper.RegularTrace.trace_eq
#check WilliamsSSE.Paper.RegularTrace.gram_apply
#check WilliamsSSE.Paper.RegularTrace.regular_row
#check WilliamsSSE.Paper.RegularTrace.nullspace
#check WilliamsSSE.Paper.RegularTrace.descent
#check WilliamsSSE.Paper.RegularTrace.height
#check WilliamsSSE.Paper.RegularTrace.vanishes
#check WilliamsSSE.Paper.RegularTrace.power
#check WilliamsSSE.Paper.RegularTrace.discard_eq
#check WilliamsSSE.Paper.RegularTrace.quotient_map
#check WilliamsSSE.Paper.RegularTrace.quotient_equations
#check WilliamsSSE.Paper.RegularTrace.bounded_nil
#check WilliamsSSE.Paper.RegularTrace.quotient_ring
#check WilliamsSSE.Paper.RegularTrace.test
#check WilliamsSSE.Paper.RegularTrace.test_iff
#check WilliamsSSE.Paper.RegularTrace.table_eq
#check WilliamsSSE.Paper.RegularTrace.effective

#print axioms SSEID.Circuit.Transitions.active_iff
#print axioms SSEID.Circuit.Transitions.verifier_iff
#check SSEID.Circuit.Transitions.NodeGates
#check SSEID.Circuit.Transitions.node_iff
#check SSEID.Circuit.Transitions.PlanGates
#check SSEID.Circuit.Transitions.plan_iff
#check SSEID.Circuit.Transitions.ProverGates
#check SSEID.Circuit.Transitions.prover_iff
#check SSEID.Circuit.Transitions.key_gates
#check SSEID.Circuit.Transitions.ActiveGates
#check SSEID.Circuit.Transitions.active_iff
#check SSEID.Circuit.Transitions.VerifierGates
#check SSEID.Circuit.Transitions.verifier_iff

#print axioms SSEID.Circuit.Messages.parse_gates
#print axioms SSEID.Circuit.Messages.slot_bit
#check SSEID.Circuit.Messages.payload
#check SSEID.Circuit.Messages.write_gates
#check SSEID.Circuit.Messages.parse_gates
#check SSEID.Circuit.Messages.length_bits
#check SSEID.Circuit.Messages.address_bits
#check SSEID.Circuit.Messages.hit_address
#check SSEID.Circuit.Messages.outside_address
#check SSEID.Circuit.Messages.query_gates
#check SSEID.Circuit.Messages.advance_index
#check SSEID.Circuit.Messages.slot_bit

#print axioms SSEID.Circuit.Messages.PeerGates.compile
#print axioms SSEID.Circuit.Messages.ClaimantGates.compile
#check SSEID.Circuit.Messages.PeerGates
#check SSEID.Circuit.Messages.PeerGates.available_size
#check SSEID.Circuit.Messages.PeerGates.idle_size
#check SSEID.Circuit.Messages.PeerGates.ask_size
#check SSEID.Circuit.Messages.PeerGates.deliver_size
#check SSEID.Circuit.Messages.PeerGates.compile
#check SSEID.Circuit.Messages.ClaimantGates
#check SSEID.Circuit.Messages.ClaimantGates.compile
#check SSEID.Circuit.Messages.VerifierGates
#check SSEID.Circuit.Messages.verifier
#check SSEID.Circuit.Messages.ScenarioGates
#check SSEID.Circuit.Messages.scenario

#print axioms SSEID.Circuit.Messages.sequential
#print axioms SSEID.Circuit.Messages.identification
#check SSEID.Circuit.Messages.sequential
#check SSEID.Circuit.Messages.identification

#print axioms WilliamsSSE.Paper.Fast.requested_local
#print axioms WilliamsSSE.Paper.Fast.stationary_local
#check WilliamsSSE.Paper.Fast.LocalTime
#check WilliamsSSE.Paper.Fast.Polytime.local_time
#check WilliamsSSE.Paper.Fast.BitTime
#check WilliamsSSE.Paper.Fast.Polytime.on_bits
#check WilliamsSSE.Paper.Fast.BitTest
#check WilliamsSSE.Paper.Fast.BitTime.test
#check WilliamsSSE.Paper.Fast.requested_local
#check WilliamsSSE.Paper.Fast.stationary_local

#print axioms WilliamsSSE.Paper.Fast.report_local
#print axioms WilliamsSSE.Paper.Fast.zero_local
#check WilliamsSSE.Paper.Fast.report_local
#check WilliamsSSE.Paper.Fast.zero_local

#print axioms WilliamsSSE.Paper.Fast.orbit_local
#check WilliamsSSE.Paper.Fast.orbit_local

#print axioms WilliamsSSE.Paper.Fast.lag_local
#check WilliamsSSE.Paper.Fast.lag_local

#print axioms WilliamsSSE.Paper.Orbit.eigen_bounds
#print axioms WilliamsSSE.Paper.Orbit.Rep.polynomial
#print axioms WilliamsSSE.Paper.Orbit.ratio_test
#check WilliamsSSE.Paper.Orbit.Height
#check WilliamsSSE.Paper.Orbit.lower
#check WilliamsSSE.Paper.Orbit.radius
#check WilliamsSSE.Paper.Orbit.reciprocal
#check WilliamsSSE.Paper.Orbit.eigen_bounds
#check WilliamsSSE.Paper.Orbit.Coefficients
#check WilliamsSSE.Paper.Orbit.Coefficients.tail
#check WilliamsSSE.Paper.Orbit.Rep.polynomial
#check WilliamsSSE.Paper.Orbit.Rep.mul
#check WilliamsSSE.Paper.Orbit.Rep.det
#check WilliamsSSE.Paper.Orbit.detCost
#check WilliamsSSE.Paper.Orbit.polyCost
#check WilliamsSSE.Paper.Orbit.Rep.polynomial_matrix
#check WilliamsSSE.Paper.Orbit.Rep.quotient
#check WilliamsSSE.Paper.Orbit.Rep.quotient_low
#check WilliamsSSE.Paper.Orbit.Rep.ratio_bounds
#check WilliamsSSE.Paper.Orbit.ratio_test

#print axioms WilliamsSSE.Paper.Machine.Bit.Tapes.track_height
#print axioms WilliamsSSE.Paper.Machine.Bit.Tapes.encoded_contents
#print axioms WilliamsSSE.Paper.Machine.Bit.Tapes.output_run
#check WilliamsSSE.Paper.Machine.Bit.Tapes.step_height
#check WilliamsSSE.Paper.Machine.Bit.Tapes.track_height
#check WilliamsSSE.Paper.Machine.Bit.Tapes.input_height
#check WilliamsSSE.Paper.Machine.Bit.Tapes.Tape.contents
#check WilliamsSSE.Paper.Machine.Bit.Tapes.Tape.read_add
#check WilliamsSSE.Paper.Machine.Bit.Tapes.encoded_contents
#check WilliamsSSE.Paper.Machine.Bit.Tapes.output_digits
#check WilliamsSSE.Paper.Machine.Bit.Tapes.exact_run
#check WilliamsSSE.Paper.Machine.Bit.Tapes.positive_path
#check WilliamsSSE.Paper.Machine.Bit.Tapes.output_run

#print axioms WilliamsSSE.Paper.Fast.Materialize.Label.local_level
#print axioms WilliamsSSE.Paper.Fast.Materialize.Label.local_bits
#check WilliamsSSE.Paper.Fast.Materialize.Label.stream_bound
#check WilliamsSSE.Paper.Fast.Materialize.Label.local_level
#check WilliamsSSE.Paper.Fast.Materialize.Label.local_bits

#print axioms SSEID.Circuit.History.real
#print axioms SSEID.Circuit.History.failure
#print axioms SSEID.Circuit.History.success
#check SSEID.Circuit.History.post_sample
#check SSEID.Circuit.History.Compatible.interact
#check SSEID.Circuit.History.Compatible.learn
#check SSEID.Circuit.History.Row
#check SSEID.Circuit.History.note
#check SSEID.Circuit.History.watch
#check SSEID.Circuit.History.forget
#check SSEID.Circuit.History.collect
#check SSEID.Circuit.History.received
#check SSEID.Circuit.History.real_length
#check SSEID.Circuit.History.sim_length
#check SSEID.Circuit.History.Buffer
#check SSEID.Circuit.History.image
#check SSEID.Circuit.History.push
#check SSEID.Circuit.History.complete
#check SSEID.Circuit.History.last_empty
#check SSEID.Circuit.History.image_inj
#check SSEID.Circuit.History.real
#check SSEID.Circuit.History.failure
#check SSEID.Circuit.History.success

#print axioms SSEID.Circuit.History.recorded_plan
#print axioms SSEID.Circuit.History.cost
#check SSEID.Circuit.History.fair_narrow
#check SSEID.Circuit.History.state_narrow
#check SSEID.Circuit.History.push_gates
#check SSEID.Circuit.History.receive_gates
#check SSEID.Circuit.History.recorded_node
#check SSEID.Circuit.History.recorded_plan
#check SSEID.Circuit.History.withHistory
#check SSEID.Circuit.History.viewPorts
#check SSEID.Circuit.History.cost

#print axioms SSEID.Circuit.History.full_view
#print axioms SSEID.Circuit.History.framed_real
#print axioms SSEID.Circuit.History.framed_sim
#print axioms SSEID.Circuit.History.framed_view
#check SSEID.Circuit.History.rich_real
#check SSEID.Circuit.History.sim_failure
#check SSEID.Circuit.History.sim_success
#check SSEID.Circuit.History.sim_forget
#check SSEID.Circuit.History.full_view
#check SSEID.Circuit.History.incoming
#check SSEID.Circuit.History.rebuild
#check SSEID.Circuit.History.Replays
#check SSEID.Circuit.History.real_replays
#check SSEID.Circuit.History.sim_replays
#check SSEID.Circuit.History.framed_real
#check SSEID.Circuit.History.framed_sim
#check SSEID.Circuit.History.framed_view

#print axioms SSEID.Circuit.OneProtocol.checked_identification
#print axioms SSEID.Circuit.OneProtocol.certificate_gap
#print axioms SSEID.Circuit.OneProtocol.premise_iff
#check SSEID.Circuit.OneProtocol.Checked
#check SSEID.Circuit.OneProtocol.matrix_word
#check SSEID.Circuit.OneProtocol.decoded_injective
#check SSEID.Circuit.OneProtocol.Certified
#check SSEID.Circuit.OneProtocol.certified_iff
#check SSEID.Circuit.OneProtocol.certificate_gap
#check SSEID.Circuit.OneProtocol.checkProbability
#check SSEID.Circuit.OneProtocol.same_probability
#check SSEID.Circuit.OneProtocol.Premise
#check SSEID.Circuit.OneProtocol.premise_iff
#check SSEID.Circuit.OneProtocol.FullPrivacy
#check SSEID.Circuit.OneProtocol.Active
#check SSEID.Circuit.OneProtocol.full_privacy
#check SSEID.Circuit.OneProtocol.Guarantees
#check SSEID.Circuit.OneProtocol.identification
#check SSEID.Circuit.OneProtocol.checked_identification
