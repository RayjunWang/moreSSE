import Paper

/-! # Statement types in manuscript order

Run with lake env lean -DwarningAsError=true Statements.lean after lake build Paper.
See Concordance.md for the interpretation and scope of each reference.
-/
set_option autoImplicit false

#check WilliamsSSE.Paper.main_results

-- Equation (1.1) | The two products of a given word and all four lag identities
#check WilliamsSSE.Square
#check WilliamsSSE.Code
#check WilliamsSSE.rectangle
#check WilliamsSSE.decode
#check WilliamsSSE.Elementary
#check WilliamsSSE.SSE
#check WilliamsSSE.Word
#check WilliamsSSE.ValidWord
#check WilliamsSSE.Checks.decode_surjective
#check WilliamsSSE.Checks.accepts
#check WilliamsSSE.Checks.accepts_prim
#check WilliamsSSE.Checks.accepts_iff
#check WilliamsSSE.Paper.Words.Products
#check WilliamsSSE.Paper.Words.Products.lag
#check WilliamsSSE.Paper.Words.Products.join
#check WilliamsSSE.Paper.Words.Products.reverse
#check WilliamsSSE.Paper.Words.inspect
#check WilliamsSSE.Paper.Words.unique_pair
#check WilliamsSSE.Paper.Words.inspect_ok
#check WilliamsSSE.Paper.Words.Reads
#check WilliamsSSE.Paper.Words.products_iff
#check WilliamsSSE.Paper.Words.checked_products
#check WilliamsSSE.Paper.Words.positive_lag
#check WilliamsSSE.Paper.Words.checked_solver
#check WilliamsSSE.AtLag
#check WilliamsSSE.ShiftEquivalent
#check WilliamsSSE.sse_implies_shiftEquivalent

-- Theorem 1.1 | Decision and a returned positive word
#check WilliamsSSE.strongShiftEquivalence_decidable
#check WilliamsSSE.Paper.Recognize.solve
#check WilliamsSSE.Paper.Recognize.solver
#check WilliamsSSE.Checks.valid_iff_sse
#check WilliamsSSE.Paper.Recognize.existsAt
#check WilliamsSSE.Paper.Machine.Bit.BoundedRun.primitive_decision

-- Theorem 1.2 | Mixing criterion, with optional periodic data
#check WilliamsSSE.Paper.Obstruction.mixing
#check WilliamsSSE.Paper.Obstruction.names
#check WilliamsSSE.Paper.Obstruction.quotient
#check WilliamsSSE.Paper.Obstruction.add
#check WilliamsSSE.Paper.Obstruction.compose
#check WilliamsSSE.Paper.Obstruction.stops
#check WilliamsSSE.Paper.Stationary.StationaryIso.single_vector
#check WilliamsSSE.Paper.Layers.coordinates
#check WilliamsSSE.Paper.Transport.sg_comparison
#check WilliamsSSE.Paper.Forward.primitive
#check WilliamsSSE.Paper.Forward.comparison
#check WilliamsSSE.Paper.Forward.inverse
#check WilliamsSSE.Paper.Forward.compose
#check WilliamsSSE.Paper.Forward.change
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

-- Section 1, two-sided shifts | Williams’ classification of two-sided shifts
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
#check WilliamsSSE.Paper.Machine.Bit.BoundedRun.primitive_edge_shifts

-- Section 1, forbidden words | Conjugacy on lists of forbidden words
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
#check WilliamsSSE.Paper.Machine.Bit.BoundedRun.primitive_forbidden

-- Section 2, stationary modules | The stationary limit and the polynomial presentation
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
#check WilliamsSSE.Bridge.Coker
#check WilliamsSSE.Bridge.turn
#check WilliamsSSE.Bridge.Model.travel
#check WilliamsSSE.Bridge.Model.dies
#check WilliamsSSE.Bridge.Model.eventually
#check WilliamsSSE.Bridge.Model.rank

-- Section 2, the rational stationary space and nonzero spectra | The rational stationary space and nonzero spectra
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
#check WilliamsSSE.Paper.Stationary.StationaryIso.word
#check WilliamsSSE.Paper.Stationary.StationaryIso.determinant
#check WilliamsSSE.Paper.Stationary.StationaryIso.trace
#check WilliamsSSE.Paper.Stationary.StationaryIso.periods

-- Section 2, the cone and the scalar on the Perron functional | The cone and the scalar on the Perron functional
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
#check WilliamsSSE.Perron.best
#check WilliamsSSE.Perron.exists_eigen
#check WilliamsSSE.Perron.both
#check WilliamsSSE.Perron.Both.shrink
#check WilliamsSSE.Perron.Both.decay
#check WilliamsSSE.Growth.bounded

-- Section 2, closed paths, strict dominance and the least-period error bound | Closed paths, strict dominance and the least-period error bound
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
#check WilliamsSSE.Streams.trace_eq_sum
#check WilliamsSSE.Periods.count_orbits
#check WilliamsSSE.Growth.small_count
#check WilliamsSSE.Paper.Conjugacy.fixed_count
#check WilliamsSSE.Paper.Conjugacy.divisor_sum
#check WilliamsSSE.Paper.Conjugacy.fixed_orbits

-- Section 2, an effective cutoff for two orbits and the least cutoff for one | An effective cutoff for two orbits and the least cutoff for one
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
#check WilliamsSSE.Growth.later
#check WilliamsSSE.Growth.geometric
#check WilliamsSSE.Paper.Primitive.twice
#check WilliamsSSE.Paper.Primitive.large
#check WilliamsSSE.Paper.Primitive.quadratic_tail
#check WilliamsSSE.Paper.Conjugacy.count_paths
#check WilliamsSSE.Paper.Conjugacy.path_minimum
#check WilliamsSSE.Paper.Conjugacy.least_period_cut

-- Section 2, cyclic records | One homeomorphism for every period of a decorated word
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

-- Lemma 2.1 | Routing a weighted edge
#check Williams.Subdivision.code_route
#check Williams.Action.code_action
#check Williams.Action.move_single
#check WilliamsSSE.Paper.Decoration.route_action
#check WilliamsSSE.Paper.Decoration.code_action
#check WilliamsSSE.Paper.Decoration.ProtectedRoute

-- Section 2, finite cuts and eventual boundary values | Realization of finite charts from their boundary recurrences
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

-- Lemma 2.2 | Realization at a finite cut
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

-- Section 3.1, algebraic inputs | Stable lifts and the image of polynomial central words
#check WilliamsSSE.Elementary.based
#check WilliamsSSE.Paper.IntegralReduction.polynomial
#check WilliamsSSE.Paper.Layers.constants
#check WilliamsSSE.Paper.Layers.full_image
#check WilliamsSSE.Paper.Layers.exact_size
#check Williams.Layer.one_layer
#check WilliamsSSE.Paper.Cycles.normal_form

-- Section 3.1, symbol laws | The three Dennis–Stein laws
#check WilliamsSSE.Paper.Symbols.ds
#check WilliamsSSE.Paper.Symbols.ds_project
#check WilliamsSSE.Paper.Symbols.central
#check WilliamsSSE.Paper.Symbols.interchange
#check WilliamsSSE.Paper.Symbols.skew
#check WilliamsSSE.Paper.Symbols.plus
#check WilliamsSSE.Paper.Symbols.second
#check WilliamsSSE.Paper.Symbols.first
#check WilliamsSSE.Paper.TriangleSymbol.any_pair
#check WilliamsSSE.Paper.TriangleSymbol.product
#check WilliamsSSE.Paper.Symbols.ds_one
#check WilliamsSSE.Paper.Residues.digit_plus
#check WilliamsSSE.Paper.Residues.digit_product
#check WilliamsSSE.Paper.Residues.digit_power
#check WilliamsSSE.Paper.Cycles.high_symbol

-- Lemma 3.1 | Cyclic decomposition and functorial truncation
#check WilliamsSSE.Paper.Layers.coordinates
#check WilliamsSSE.Paper.Layers.symbol_basis
#check WilliamsSSE.Paper.Layers.truncate
#check WilliamsSSE.Paper.Layers.exact_size
#check WilliamsSSE.Paper.Layers.encode_rotation
#check WilliamsSSE.Paper.Cycles.in_symbols
#check WilliamsSSE.Paper.Cycles.weighted
#check WilliamsSSE.Paper.Cycles.weight_sign
#check WilliamsSSE.Paper.Cycles.normal_form
#check WilliamsSSE.Paper.Cycles.symbol_order
#check WilliamsSSE.Paper.Cycles.project_generator
#check WilliamsSSE.Paper.Cycles.high_symbol

-- Section 3.1, coding | Polynomial and word codes
#check WilliamsSSE.Paper.CentralWord.Terms
#check WilliamsSSE.Paper.CentralWord.value
#check WilliamsSSE.Paper.CentralWord.times
#check WilliamsSSE.Paper.CentralWord.represent
#check WilliamsSSE.Paper.CentralWord.onto
#check WilliamsSSE.Paper.CentralWord.value_eq
#check WilliamsSSE.Paper.CentralWord.cross_prim
#check WilliamsSSE.Paper.CentralWord.tally_prim
#check WilliamsSSE.Paper.CentralWord.same_prim
#check WilliamsSSE.Paper.CentralWord.run
#check WilliamsSSE.Paper.CentralWord.run_onto
#check WilliamsSSE.Paper.CentralWord.run_star
#check WilliamsSSE.Paper.CentralWord.run_atZero
#check WilliamsSSE.Paper.CentralWord.run_relative
#check WilliamsSSE.Paper.CentralWord.valid_relative
#check WilliamsSSE.Paper.CentralWord.relative_prim

-- Section 3.1, projection | Testing the elementary projection
#check WilliamsSSE.Paper.CentralWord.extent
#check WilliamsSSE.Paper.CentralWord.away
#check WilliamsSSE.Paper.CentralWord.linear
#check WilliamsSSE.Paper.CentralWord.fixes_iff
#check WilliamsSSE.Paper.CentralWord.action_length
#check WilliamsSSE.Paper.CentralWord.evaluate
#check WilliamsSSE.Paper.CentralWord.central
#check WilliamsSSE.Paper.CentralWord.central_iff
#check WilliamsSSE.Paper.CentralWord.central_prim

-- Section 3.1, derivation | Enumeration of word equalities
#check WilliamsSSE.Paper.CentralWord.inputs
#check WilliamsSSE.Paper.CentralWord.true_inputs
#check WilliamsSSE.Paper.CentralWord.stage
#check WilliamsSSE.Paper.CentralWord.Derived
#check WilliamsSSE.Paper.CentralWord.true_stage
#check WilliamsSSE.Paper.CentralWord.Derived.sound
#check WilliamsSSE.Paper.CentralWord.from_inputs
#check WilliamsSSE.Paper.CentralWord.Derived.product
#check WilliamsSSE.Paper.CentralWord.mark_eq
#check WilliamsSSE.Paper.CentralWord.wordMonoid
#check WilliamsSSE.Paper.CentralWord.roots
#check WilliamsSSE.Paper.CentralWord.descend_word
#check WilliamsSSE.Paper.CentralWord.derives_iff
#check WilliamsSSE.Paper.CentralWord.initial_prim
#check WilliamsSSE.Paper.CentralWord.advance_prim
#check WilliamsSSE.Paper.CentralWord.stage_prim
#check WilliamsSSE.Paper.CentralWord.membership_prim

-- Section 3.1, central | Computation of the tuple
#check WilliamsSSE.Paper.CentralWord.symbol_value
#check WilliamsSSE.Paper.CentralWord.slot_value
#check WilliamsSSE.Paper.CentralWord.vector_digits
#check WilliamsSSE.Paper.CentralWord.digits_vector
#check WilliamsSSE.Paper.CentralWord.copies_value
#check WilliamsSSE.Paper.CentralWord.form_value
#check WilliamsSSE.Paper.CentralWord.rep_value
#check WilliamsSSE.Paper.CentralWord.rep_prim
#check WilliamsSSE.Paper.CentralWord.good_iff
#check WilliamsSSE.Paper.CentralWord.halts
#check WilliamsSSE.Paper.CentralWord.selected
#check WilliamsSSE.Paper.CentralWord.index_computable
#check WilliamsSSE.Paper.CentralWord.solver_computable
#check WilliamsSSE.Paper.CentralWord.rejects
#check WilliamsSSE.Paper.CentralWord.computes
#check WilliamsSSE.Paper.CentralWord.calculation

-- Section 3.2, unit factors | Ordered unit factors and the auxiliary coordinate
#check WilliamsSSE.Paper.TriangleSymbol.tor
#check WilliamsSSE.Paper.TriangleSymbol.brace
#check WilliamsSSE.Paper.TriangleSymbol.common_first
#check WilliamsSSE.Paper.TriangleSymbol.as_bracket
#check WilliamsSSE.Paper.TriangleSymbol.multiply
#check WilliamsSSE.Paper.TriangleSymbol.left_mul
#check WilliamsSSE.Paper.TriangleSymbol.right_mul
#check WilliamsSSE.Paper.TriangleSymbol.skew
#check WilliamsSSE.Paper.TriangleSymbol.negative
#check WilliamsSSE.Paper.TriangleSymbol.common_last
#check WilliamsSSE.Paper.TriangleSymbol.same_index
#check WilliamsSSE.Paper.TriangleSymbol.split
#check WilliamsSSE.Paper.TriangleSymbol.any_pair
#check WilliamsSSE.Paper.TriangleSymbol.spare
#check WilliamsSSE.Paper.TriangleSymbol.auxiliary_index
#check WilliamsSSE.Paper.TriangleSymbol.opposite
#check WilliamsSSE.Paper.TriangleSymbol.corrections

-- Lemma 3.2 | Transfer with the unstripped comparison
#check WilliamsSSE.Paper.Transfer.change_ring
#check WilliamsSSE.Paper.Transfer.transfer

-- Lemma 3.3 | Dependence on the map, composition, transport and sums
#check WilliamsSSE.Paper.Boundary.invariant
#check WilliamsSSE.Detection.constant
#check Williams.Congruence.Character.compose
#check Williams.Congruence.Character.change_common
#check Williams.Congruence.Character.conjugate
#check Williams.Congruence.Character.add
#check Williams.Congruence.Character.disjoint
#check Williams.Congruence.Character.kernel
#check Williams.Congruence.Character.identity
#check Williams.Congruence.Character.inverse
#check Williams.Congruence.Character.move_display
#check Williams.Congruence.Character.disjoint_move
#check Williams.Congruence.Character.left_extra
#check Williams.Congruence.Character.right_extra
#check Williams.Congruence.Character.combine
#check Williams.Congruence.Character.relabel
#check Williams.Congruence.Character.swap_block
#check Williams.Congruence.Character.switch_names
#check Williams.Congruence.Character.move_central
#check Williams.Congruence.Character.reindex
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

-- Section 3.3, elementary words | From integer elimination to a stable polynomial word
#check WilliamsSSE.Paper.IntegralReduction.Fixed
#check WilliamsSSE.Paper.IntegralReduction.Step
#check WilliamsSSE.Paper.IntegralReduction.Step.add
#check WilliamsSSE.Paper.IntegralReduction.Step.primitive
#check WilliamsSSE.Paper.IntegralReduction.least
#check WilliamsSSE.Paper.IntegralReduction.unit_entry
#check WilliamsSSE.Paper.IntegralReduction.Step.place
#check WilliamsSSE.Paper.IntegralReduction.Step.last
#check WilliamsSSE.Paper.IntegralReduction.diagonal_entry
#check WilliamsSSE.Paper.IntegralReduction.Step.clear
#check WilliamsSSE.Paper.IntegralReduction.finish
#check WilliamsSSE.Paper.IntegralReduction.remaining
#check WilliamsSSE.Paper.IntegralReduction.integer
#check WilliamsSSE.Paper.IntegralReduction.constant
#check WilliamsSSE.Elementary.higman
#check WilliamsSSE.Elementary.nilpotent
#check WilliamsSSE.Elementary.turn_stable
#check WilliamsSSE.Elementary.reduction
#check WilliamsSSE.Elementary.based
#check WilliamsSSE.Elementary.transfer
#check WilliamsSSE.Paper.IntegralReduction.polynomial

-- Lemma 3.4 | Paired words over a general fibre square
#check WilliamsSSE.Paper.Fibre.Parallel
#check WilliamsSSE.Paper.Fibre.dbl_dim
#check WilliamsSSE.Paper.Fibre.lift_pair
#check WilliamsSSE.Paper.Fibre.descend
#check WilliamsSSE.Paper.Fibre.criterion

-- Lemma 3.5 | The two-slot boundary and depth reduction
#check WilliamsSSE.Paper.Boundary.domain
#check WilliamsSSE.Paper.Boundary.boundary
#check WilliamsSSE.Paper.Boundary.equal
#check WilliamsSSE.Paper.Boundary.inverse
#check WilliamsSSE.Paper.Boundary.comparison
#check WilliamsSSE.Paper.Boundary.onto
#check WilliamsSSE.Paper.Boundary.depth
#check Williams.Congruence.PolynomialCase.depth
#check Williams.Depth.descent

-- Lemma 3.6 | Removal of identity coordinates
#check Williams.Stability.short_of_dim
#check Williams.Stability.stability
#check Williams.Stability.remove_one

-- Lemma 3.7 | Rotation and exchange characters
#check WilliamsSSE.Rotation.value
#check WilliamsSSE.Paper.Cycles.in_symbols
#check WilliamsSSE.Paper.Cycles.tick
#check WilliamsSSE.Paper.Cycles.kernel
#check WilliamsSSE.Paper.Cycles.exchange
#check WilliamsSSE.Paper.Cycles.exchange_relative
#check WilliamsSSE.Paper.Cycles.series
#check WilliamsSSE.Paper.Cycles.late
#check WilliamsSSE.Paper.Cycles.generator
#check WilliamsSSE.Paper.Cycles.one
#check WilliamsSSE.Paper.Cycles.rotation_charge
#check WilliamsSSE.Paper.Cycles.top_coordinate
#check WilliamsSSE.Paper.Cycles.indices
#check WilliamsSSE.Paper.Cycles.mem_indices
#check WilliamsSSE.Paper.Cycles.cutoff_sum
#check WilliamsSSE.Paper.Cycles.exchange_charge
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

-- Lemma 4.1 | Order of omitted pivots
#check WilliamsSSE.Paper.Locality.pivots
#check Williams.Restriction.Network.Separated.closed
#check Williams.Restriction.Cut.Closed.reorder
#check Williams.Restriction.Cut.Slide.sweep

-- Lemma 4.2 | Bipartite restriction
#check Williams.Restriction.Cut.endpoint
#check Williams.Restriction.lifted_restriction
#check Williams.Restriction.Network.Separated.compare

-- Corollary 4.3 | Aligned restriction
#check Williams.Restriction.Matched.relative_one
#check Williams.Restriction.aligned_restriction
#check Williams.Restriction.Network.Separated.aligned

-- Lemma 4.4 | Changing the word length and transporting a decorated arrow
#check Williams.Restriction.Windows.Catalogue
#check Williams.Restriction.Windows.Coded
#check Williams.Restriction.Windows.incidence_comparison
#check Williams.Restriction.Windows.half_comparison
#check WilliamsSSE.Paper.Locality.zero_on_word
#check WilliamsSSE.Paper.Locality.transport_words
#check WilliamsSSE.Paper.Obstruction.change
#check WilliamsSSE.Paper.Obstruction.compose
#check WilliamsSSE.Paper.Windows.catalogue
#check WilliamsSSE.Paper.Windows.keys
#check WilliamsSSE.Paper.Windows.names
#check WilliamsSSE.Paper.Windows.edge
#check WilliamsSSE.Paper.Windows.starts
#check WilliamsSSE.Paper.Windows.real_letters
#check WilliamsSSE.Paper.Windows.empty
#check WilliamsSSE.Paper.Windows.Pair
#check WilliamsSSE.Paper.Windows.exists_pair
#check WilliamsSSE.Paper.Windows.coded
#check WilliamsSSE.Paper.Windows.Pair.spec
#check WilliamsSSE.Paper.Windows.splice
#check WilliamsSSE.Paper.Windows.middle
#check WilliamsSSE.Paper.Windows.count_middle
#check WilliamsSSE.Paper.Windows.Pair.forward
#check WilliamsSSE.Paper.Windows.Pair.backward
#check WilliamsSSE.Paper.Windows.Both
#check WilliamsSSE.Paper.Windows.incidence
#check WilliamsSSE.Paper.Windows.alternating
#check WilliamsSSE.Paper.Conjugacy.delta_comp
#check WilliamsSSE.Paper.Conjugacy.prescribed_zero
#check WilliamsSSE.Paper.Conjugacy.delta_transport
#check WilliamsSSE.Paper.Conjugacy.identify
#check WilliamsSSE.Paper.Conjugacy.identify_mk
#check WilliamsSSE.Paper.Conjugacy.identify_inverse
#check WilliamsSSE.Paper.Conjugacy.omega_comp
#check WilliamsSSE.Paper.Conjugacy.omega_transport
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

-- Proposition 4.5 | Finite stopping and the induced isomorphism
#check WilliamsSSE.Paper.Obstruction.reduce_val
#check WilliamsSSE.Paper.Obstruction.reduce_image
#check WilliamsSSE.Paper.Obstruction.descend_class
#check WilliamsSSE.Paper.Obstruction.iso
#check WilliamsSSE.Paper.Obstruction.lift_iff

-- Lemma 4.6 | Common short edges at the stated cutoff
#check WilliamsSSE.Paper.Locality.improve
#check WilliamsSSE.Paper.Locality.common
#check WilliamsSSE.Paper.Locality.exact_level
#check WilliamsSSE.Paper.Locality.realize_at
#check WilliamsSSE.Paper.Locality.price_eq_vector
#check WilliamsSSE.Paper.Transport.neutralMatch
#check WilliamsSSE.Paper.Transport.AtHeight
#check WilliamsSSE.Paper.Locality.single_height
#check WilliamsSSE.Paper.Locality.quotient
#check WilliamsSSE.Paper.Forward.aligned
#check Williams.Restriction.Truncation.vanish
#check Williams.Restriction.Chains.private_separation
#check Williams.Restriction.common_step
#check WilliamsSSE.Paper.Subdivision.Weighted
#check WilliamsSSE.Paper.Subdivision.Weighted.short
#check WilliamsSSE.Paper.Subdivision.Weighted.Node
#check WilliamsSSE.Paper.Subdivision.Weighted.Dart
#check WilliamsSSE.Paper.Subdivision.Weighted.distances
#check WilliamsSSE.Paper.Subdivision.Weighted.Legal
#check WilliamsSSE.Paper.Subdivision.Weighted.Legal.retains
#check WilliamsSSE.Paper.Subdivision.names
#check WilliamsSSE.Paper.Subdivision.parts
#check WilliamsSSE.Paper.Subdivision.Names.graph
#check WilliamsSSE.Paper.Subdivision.Names.realizes
#check WilliamsSSE.Paper.Subdivision.alternates
#check WilliamsSSE.Paper.Subdivision.separated
#check WilliamsSSE.Paper.Subdivision.EqualCosts
#check WilliamsSSE.Paper.Subdivision.comparison
#check WilliamsSSE.Paper.Subdivision.joins
#check WilliamsSSE.Paper.Subdivision.forward
#check WilliamsSSE.Paper.Subdivision.backward
#check WilliamsSSE.Paper.Subdivision.retained_products
#check WilliamsSSE.Paper.Subdivision.first_step
#check WilliamsSSE.Paper.Subdivision.zero_incidence
#check WilliamsSSE.Paper.Subdivision.restrict_both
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

-- Lemma 5.1 | Forcing three parallel edges
#check WilliamsSSE.Paper.Parallel.product
#check WilliamsSSE.Paper.Parallel.full
#check WilliamsSSE.Paper.Parallel.advance
#check WilliamsSSE.Paper.Parallel.shorten
#check WilliamsSSE.Paper.Parallel.parallel

-- Lemma 5.2 | A matched marker with all prescribed orbit counts
#check WilliamsSSE.Marker.paired
#check WilliamsSSE.Marker.Pin.same
#check WilliamsSSE.Perron.common
#check WilliamsSSE.Paper.Parallel.multiple
#check WilliamsSSE.Paper.Parallel.early
#check WilliamsSSE.Paper.Parallel.later
#check WilliamsSSE.Paper.Parallel.matched

-- Lemma 5.3 | Logarithmic word length for protected cycles
#check WilliamsSSE.Paper.Protected.avoid
#check WilliamsSSE.Paper.Protected.fresh
#check WilliamsSSE.Paper.Protected.Family
#check WilliamsSSE.Paper.Protected.Family.induced
#check WilliamsSSE.Paper.Protected.logarithmic
#check WilliamsSSE.Paper.Protected.polynomial
#check WilliamsSSE.Paper.Protected.sparse
#check WilliamsSSE.Paper.Protected.complement

-- Section 6, series algebra | The weighted series algebra, the matrix norm and the larger disk
#check Williams.Crossing.Inside
#check Williams.Rounding.Size
#check Williams.Rounding.Bound
#check WilliamsSSE.Paper.Series.sum_iff
#check WilliamsSSE.Paper.Series.disk
#check WilliamsSSE.Paper.Series.member
#check WilliamsSSE.Paper.Series.coordinates
#check WilliamsSSE.Paper.Series.injective
#check WilliamsSSE.Paper.Series.surjective
#check WilliamsSSE.Paper.Series.isometry
#check WilliamsSSE.Paper.Series.diskRing
#check WilliamsSSE.Paper.Series.diskAlgebra
#check WilliamsSSE.Paper.Series.diskComplete
#check WilliamsSSE.Paper.Series.banach
#check WilliamsSSE.Paper.Series.size_iff
#check WilliamsSSE.Paper.Series.rowNorm
#check WilliamsSSE.Paper.Series.rowNorm_le
#check WilliamsSSE.Paper.Series.transpose
#check WilliamsSSE.Paper.Series.rowNorm_mul
#check WilliamsSSE.Paper.Series.bound_iff
#check WilliamsSSE.Paper.Series.matrix_iff
#check WilliamsSSE.Paper.Series.analytic_disk
#check WilliamsSSE.Paper.Series.analytic_matrix

-- Proposition 6.1 | Paired normalization at every sufficiently large dyadic cutoff
#check WilliamsSSE.Perron.joint
#check WilliamsSSE.Duration.equal_cycles
#check WilliamsSSE.Paper.Normalization.paired
#check WilliamsSSE.Paper.Normalization.Paired
#check WilliamsSSE.Paper.Normalization.Side
#check WilliamsSSE.Paper.Normalization.Presented
#check WilliamsSSE.Paper.Normalization.LowPart
#check WilliamsSSE.Paper.Normalization.HighPart
#check WilliamsSSE.Paper.Normalization.dimensions
#check WilliamsSSE.Paper.Normalization.translate
#check WilliamsSSE.Paper.Normalization.subexponential
#check WilliamsSSE.Paper.Normalization.short
#check WilliamsSSE.Paper.Normalization.supply
#check WilliamsSSE.Paper.Normalization.Paired.phases
#check WilliamsSSE.Paper.Normalization.Changes
#check WilliamsSSE.Paper.Normalization.After
#check WilliamsSSE.Paper.Normalization.paired_analytic
#check WilliamsSSE.Paper.Normalization.Chosen.uniform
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

-- Section 6, uniform estimates | One explicit logarithmic loss and analyticity for all the phase choices
#check WilliamsSSE.Timing.budget
#check WilliamsSSE.Timing.length
#check WilliamsSSE.Paper.Normalization.Chosen
#check WilliamsSSE.Paper.Normalization.subexponential
#check WilliamsSSE.Paper.Normalization.translate
#check WilliamsSSE.Paper.Normalization.uniformLoss
#check WilliamsSSE.Paper.Normalization.loss_limit
#check WilliamsSSE.Paper.Normalization.factorBase
#check WilliamsSSE.Paper.Normalization.within
#check WilliamsSSE.Paper.Normalization.Chosen.window
#check WilliamsSSE.Paper.Normalization.TailEstimates
#check WilliamsSSE.Paper.Normalization.Chosen.tail
#check WilliamsSSE.Paper.Normalization.InverseBound
#check WilliamsSSE.Paper.Normalization.Chosen.internal
#check WilliamsSSE.Paper.Normalization.Estimates
#check WilliamsSSE.Paper.Normalization.paired_analytic
#check WilliamsSSE.Paper.Normalization.Chosen.uniform

-- Lemma 7.1 | Redundant generators and the finite quotient
#check Williams.Marks.compress
#check Williams.Marks.align
#check WilliamsSSE.Paper.ReductionLists.shorten
#check WilliamsSSE.Paper.ReductionLists.killed_image
#check WilliamsSSE.Paper.ReductionLists.quotient

-- Proposition 7.2 | An integral lift with both evaluation identities
#check Williams.Marks.triangular
#check Williams.Marks.polynomial_reduced
#check WilliamsSSE.Bridge.corrected
#check WilliamsSSE.Paper.Interpolation.blocks
#check WilliamsSSE.Paper.Interpolation.Result
#check WilliamsSSE.Paper.Interpolation.Arc.line
#check WilliamsSSE.Paper.Interpolation.polynomial
#check Williams.Marks.polynomial_pair

-- Proposition 8.1 | Analytic paths and the degree of the left multiplier
#check WilliamsSSE.Paper.Interpolation.corrected
#check Williams.Transport.two_point
#check WilliamsSSE.Paper.Interpolation.degree
#check WilliamsSSE.Paper.Interpolation.Multipliers
#check WilliamsSSE.Paper.Interpolation.ScaleData
#check WilliamsSSE.Paper.Interpolation.input
#check WilliamsSSE.Paper.Interpolation.Result.curves
#check WilliamsSSE.Paper.Interpolation.Deformation
#check WilliamsSSE.Paper.Interpolation.real_path

-- Lemma 9.1 | Integral tracking on both sides
#check Williams.Rounding.WeightedPath
#check Williams.Rounding.Coupled
#check Williams.Rounding.ClosePair
#check Williams.Rounding.Move
#check Williams.Rounding.Reversible
#check Williams.Rounding.Eight
#check Williams.Rounding.Tiny
#check WilliamsSSE.Paper.Tracking.Partition
#check WilliamsSSE.Paper.Tracking.Fine
#check WilliamsSSE.Paper.Tracking.integral
#check WilliamsSSE.Paper.Tracking.products
#check WilliamsSSE.Paper.Tracking.Small
#check WilliamsSSE.Paper.Tracking.overhead
#check WilliamsSSE.Paper.Tracking.applicable

-- Proposition 10.1 | The finite test and the action on generators
#check Williams.Crossing.Window
#check Williams.Crossing.RootTest
#check Williams.Crossing.PrefixInverse
#check Williams.Crossing.TestGraph
#check Williams.Crossing.LowList
#check Williams.Crossing.TestRemainder
#check Williams.Crossing.Lifted
#check Williams.Crossing.SignedTest
#check Williams.Crossing.certificate_to_sse
#check Williams.Crossing.certificate_to_action
#check Williams.Crossing.certificate_to_word
#check Williams.Crossing.common_certificates

-- Example 10.2 | The three-mark example at cutoff 65,536
#check WilliamsSSE.Paper.Forbidden.data
#check WilliamsSSE.Paper.Forbidden.formula
#check WilliamsSSE.Paper.Forbidden.finish
#check WilliamsSSE.Paper.Forbidden.first_return
#check WilliamsSSE.Paper.Forbidden.second_return
#check WilliamsSSE.Paper.Forbidden.impossible
#check WilliamsSSE.Paper.Forbidden.denominator
#check WilliamsSSE.Paper.Forbidden.inverse_coeff
#check WilliamsSSE.Paper.Forbidden.reciprocal_prefix
#check WilliamsSSE.Paper.Forbidden.integral_source
#check WilliamsSSE.Paper.Forbidden.cut
#check WilliamsSSE.Paper.Forbidden.error_formula
#check WilliamsSSE.Paper.Forbidden.all
#check WilliamsSSE.Paper.Forbidden.Side.row_norm
#check WilliamsSSE.Paper.Forbidden.lead
#check WilliamsSSE.Paper.Forbidden.determinant
#check WilliamsSSE.Paper.Forbidden.AtRoot.unique
#check WilliamsSSE.Paper.Forbidden.AtRoot.test
#check WilliamsSSE.Paper.Forbidden.row_inverse
#check WilliamsSSE.Paper.Forbidden.AtRoot.unscaled
#check WilliamsSSE.Paper.Forbidden.AtRoot.sign
#check WilliamsSSE.Paper.Forbidden.block_eq
#check WilliamsSSE.Paper.Forbidden.Side.test
#check WilliamsSSE.Paper.Forbidden.example_result

-- Theorem 11.1 | Elimination and extension with the prescribed product
#check Williams.Components.RecurrentModel
#check Williams.Components.recurrent_model
#check Williams.Components.Choice
#check Williams.Components.TestReturn
#check Williams.Components.ByReturns
#check Williams.Components.Realizes
#check Williams.Components.recurrent_reduction
#check Williams.Components.ordered_extension
#check Williams.Components.prescribed_reduction
#check Williams.Components.extension_criterion
#check Williams.PositiveDelay.ordered_iff
#check Williams.PositiveDelay.word_decision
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

-- Lemma 12.1 | Perron signs on the stable row spaces
#check WilliamsSSE.Paper.Clearing.Base.image_at
#check WilliamsSSE.Paper.Clearing.Base.kernel_at
#check WilliamsSSE.Paper.Clearing.Base.rep
#check WilliamsSSE.Paper.Clearing.Rep.equal
#check WilliamsSSE.Paper.Clearing.group_iff
#check WilliamsSSE.Paper.Clearing.FilteredIso
#check WilliamsSSE.Paper.Clearing.extend_eval
#check WilliamsSSE.Paper.Clearing.Iso.clears
#check WilliamsSSE.Paper.Clearing.Reads.action
#check WilliamsSSE.Paper.Clearing.multipliers
#check WilliamsSSE.Paper.Clearing.plus_iff
#check Williams.PositiveDelay.weighted_tests
#check Williams.PositiveDelay.delay_bound
#check Williams.PositiveDelay.sign_bound
#check WilliamsSSE.Paper.Clearing.signed_criterion
#check WilliamsSSE.Paper.Clearing.FilteredIso.lemma_sign
#check WilliamsSSE.Paper.Clearing.intrinsic_of_lag

-- Section 12.3, rational radical | The Jacobson radical and the regular trace equations
#check WilliamsSSE.Order.regular
#check WilliamsSSE.Order.stable
#check WilliamsSSE.Order.Trace
#check WilliamsSSE.Order.isTrace
#check WilliamsSSE.Order.Trace.radical
#check WilliamsSSE.Order.Reduction
#check WilliamsSSE.Order.cut
#check WilliamsSSE.Order.quotient
#check WilliamsSSE.Order.Perfect
#check WilliamsSSE.Paper.StableOrder.discard
#check WilliamsSSE.Paper.StableOrder.reduced
#check WilliamsSSE.Paper.Forms.IntegralAction.structureTable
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

-- Lemma 12.2 | Localized left modules and generators as unit coordinates
#check WilliamsSSE.Paper.OrderLocalization.fractions
#check WilliamsSSE.Paper.OrderLocalization.mem_iff
#check WilliamsSSE.Paper.OrderLocalization.corresponds
#check WilliamsSSE.Paper.OrderLocalization.mismatch
#check WilliamsSSE.Paper.OrderLocalization.input
#check WilliamsSSE.Paper.OrderLocalization.basis_for
#check WilliamsSSE.Paper.OrderLocalization.test
#check WilliamsSSE.Paper.Address.choose
#check WilliamsSSE.Paper.OrderLocalization.decision
#check WilliamsSSE.Paper.OrderLocalization.units
#check WilliamsSSE.Paper.Corner.generates
#check WilliamsSSE.Paper.OrderLocalization.values
#check WilliamsSSE.Paper.OrderLocalization.generators

-- Lemma 12.3 | One finite list for all finite targets
#check WilliamsSSE.Paper.OrderLocalization.lift_unit
#check WilliamsSSE.Paper.Corner.returns
#check WilliamsSSE.Paper.Corner.Layers.generate
#check WilliamsSSE.Paper.Corner.universal
#check WilliamsSSE.Paper.Corner.kernel_image
#check WilliamsSSE.Paper.OrderLocalization.kernel
#check WilliamsSSE.Paper.OrderLocalization.AllImages
#check WilliamsSSE.Paper.OrderLocalization.finiteCodes
#check WilliamsSSE.Paper.OrderLocalization.deviation_iff
#check WilliamsSSE.Paper.OrderLocalization.section_of_basis
#check WilliamsSSE.Paper.OrderLocalization.clears_vec
#check WilliamsSSE.Paper.OrderLocalization.lift_code
#check WilliamsSSE.Paper.OrderLocalization.finite_spec
#check WilliamsSSE.Paper.StableOrder.reduce_basis
#check WilliamsSSE.Paper.StableOrder.vanish
#check WilliamsSSE.Paper.OrderLocalization.result
#check WilliamsSSE.Paper.OrderLocalization.reduced_codes
#check WilliamsSSE.Paper.OrderLocalization.arbitrary

-- Lemma 12.4 | Additivity and independence for a localized lattice
#check WilliamsSSE.Paper.LatticeCharacter.exact_character
#check WilliamsSSE.Paper.LatticeCharacter.finite_index
#check WilliamsSSE.Paper.LatticeCharacter.independent
#check WilliamsSSE.Paper.LatticeCharacter.Admits.in_basis
#check WilliamsSSE.Paper.LatticeCharacter.Admits.on_exact
#check WilliamsSSE.Paper.LatticeCharacter.stationary_stable
#check WilliamsSSE.Paper.LatticeCharacter.stationary_localizations
#check WilliamsSSE.Paper.LatticeCharacter.stationary_additive
#check WilliamsSSE.Paper.LatticeCharacter.stationary_independent

-- Theorem 12.5 | The determinant on each generalized eigenspace
#check WilliamsSSE.Paper.LatticeCharacter.Allowed
#check WilliamsSSE.Paper.LatticeCharacter.Clears
#check WilliamsSSE.Paper.LatticeCharacter.unitCharacter
#check WilliamsSSE.Paper.LatticeCharacter.xi_read
#check WilliamsSSE.Paper.Primary.space
#check WilliamsSSE.Paper.Primary.offset
#check WilliamsSSE.Paper.Primary.exponent
#check WilliamsSSE.Paper.Primary.primaryDet
#check WilliamsSSE.Paper.LatticeCharacter.Eigen
#check WilliamsSSE.Paper.LatticeCharacter.Representatives
#check WilliamsSSE.Paper.LatticeCharacter.representatives_exist
#check WilliamsSSE.Paper.LatticeCharacter.Representatives.covers
#check WilliamsSSE.Paper.LatticeCharacter.determinant_formula
#check WilliamsSSE.Paper.LatticeCharacter.stationary_determinant

-- Section 13 | Termination of the algorithm
#check WilliamsSSE.Timing.primitive_realization
#check WilliamsSSE.parameters_suffice
#check solution
#check WilliamsSSE.Paper.Recognize.algorithm_iff
#check WilliamsSSE.Paper.Recognize.solver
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

-- Corollary 14.1 | All periods and the original-time action
#check WilliamsSSE.Paper.all_periods
#check WilliamsSSE.Paper.Stationary.all_ordered_realized
#check WilliamsSSE.Paper.Stationary.automorphisms
#check WilliamsSSE.Paper.Stationary.image_quotient

-- Corollary 14.2 | Deciding prescribed images of finitely many periodic points
#check WilliamsSSE.Paper.Named.Request
#check WilliamsSSE.Paper.Named.spells_iff
#check WilliamsSSE.Paper.Named.least_exact
#check WilliamsSSE.Paper.Named.delayed_same
#check WilliamsSSE.Paper.Named.mapsWord_iff
#check WilliamsSSE.Paper.Named.all_tables
#check WilliamsSSE.Paper.Named.agrees_iff
#check WilliamsSSE.Paper.Named.tablePrice_eq
#check WilliamsSSE.Paper.Named.all_lags
#check WilliamsSSE.Paper.Named.computes_group
#check WilliamsSSE.Paper.Named.occurs_iff
#check WilliamsSSE.Paper.Named.reader
#check WilliamsSSE.Paper.Named.decide_variable
#check WilliamsSSE.Paper.Named.decide_given
#check WilliamsSSE.Paper.Named.representable
#check WilliamsSSE.Paper.Named.advance
#check WilliamsSSE.Paper.Named.forward_exists
#check WilliamsSSE.Paper.Named.decide_columns
#check WilliamsSSE.Paper.Named.columns
#check WilliamsSSE.Paper.Named.variableAction

-- Example 14.3 | Exchange of the two fixed points in the binary shift
#check WilliamsSSE.Paper.Decoration.Binary.fixed_count
#check WilliamsSSE.Paper.Decoration.Binary.alternating_count
#check WilliamsSSE.Paper.Decoration.Binary.request
#check WilliamsSSE.Paper.Decoration.Binary.price
#check WilliamsSSE.Paper.Decoration.Binary.nonzero
#check WilliamsSSE.Paper.Decoration.Binary.example_binary
#check WilliamsSSE.Paper.Decoration.Binary.flips
#check WilliamsSSE.Paper.Decoration.Binary.identity_action
#check WilliamsSSE.Paper.Decoration.Binary.result_at
#check WilliamsSSE.Paper.Decoration.Binary.alternates
#check WilliamsSSE.Paper.Decoration.Binary.changes
#check WilliamsSSE.Paper.Decoration.Binary.restores
#check WilliamsSSE.Paper.Decoration.Binary.explicit_word

-- Corollary 14.4 | Full shifts
#check WilliamsSSE.Paper.Spectrum.detP
#check WilliamsSSE.Paper.sse_detP
#check WilliamsSSE.Paper.recurrent_lag
#check WilliamsSSE.Paper.recurrent_full
#check WilliamsSSE.Paper.full_shift

-- Corollary 14.5 | Two-state graphs and the prescribed Baker rectangle
#check WilliamsSSE.Paper.two_tail
#check WilliamsSSE.Paper.two_state
#check WilliamsSSE.Paper.Baker.signed
#check WilliamsSSE.Paper.Baker.determinant
#check WilliamsSSE.Paper.Baker.forward
#check WilliamsSSE.Paper.Baker.equivalent

-- Corollary 14.6 | Sharp stopping levels
#check WilliamsSSE.Paper.Renewal.exampleAt
#check WilliamsSSE.Paper.Renewal.periods
#check WilliamsSSE.Paper.Renewal.examples

-- Theorem 15.1 | Counting strong classes and computing the affine action
#check WilliamsSSE.Paper.Partners.finite_bound
#check WilliamsSSE.Paper.Named.orderedImage_iff
#check WilliamsSSE.Paper.Named.intrinsic_index
#check WilliamsSSE.Paper.Joint.phase_test
#check WilliamsSSE.Paper.Joint.parts
#check WilliamsSSE.Paper.Joint.extend_all
#check WilliamsSSE.Paper.Joint.classify
#check WilliamsSSE.Paper.Joint.Classifier.actionGroup
#check WilliamsSSE.Paper.Joint.Classifier.orbits
#check WilliamsSSE.Paper.Listing.total_exact
#check WilliamsSSE.Paper.Listing.roster
#check WilliamsSSE.Paper.Listing.representatives
#check WilliamsSSE.Paper.SelfAction.views_iff
#check WilliamsSSE.Paper.SelfAction.distinguish
#check WilliamsSSE.Paper.SelfAction.bounded
#check WilliamsSSE.Paper.SelfAction.boxed
#check WilliamsSSE.Paper.SelfAction.compute
#check WilliamsSSE.Paper.SelfAction.orbit_iff
#check WilliamsSSE.Paper.SelfAction.orbit_count
#check WilliamsSSE.Paper.AffineLabels.translates
#check WilliamsSSE.Paper.AffineLabels.align
#check WilliamsSSE.Paper.AffineLabels.return_preserves
#check WilliamsSSE.Paper.AffineLabels.restrict_pre
#check WilliamsSSE.Paper.AffineLabels.product_preserves
#check WilliamsSSE.Paper.AffineLabels.affine
#check WilliamsSSE.Paper.AffineLabels.compatible_affine
#check WilliamsSSE.Paper.AffineLabels.affine_table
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

-- Lemma 15.2 | Every obstruction class occurs
#check WilliamsSSE.Paper.Saturation.BoundedLift.rotation
#check WilliamsSSE.Paper.Saturation.BoundedLift.digits
#check WilliamsSSE.Paper.Saturation.small
#check WilliamsSSE.Paper.Saturation.perturb
#check WilliamsSSE.Paper.Saturation.restore_cut
#check WilliamsSSE.Paper.Saturation.positive
#check WilliamsSSE.Paper.Saturation.realizes_lift
#check WilliamsSSE.Paper.Saturation.realize
#check WilliamsSSE.Paper.Saturation.saturated
#check WilliamsSSE.Paper.Named.intrinsic_onto

-- Equation (16.1) | The two indices and the missing periods
#check WilliamsSSE.Paper.SplitIndex.subgroup
#check WilliamsSSE.Paper.SplitIndex.word_iff
#check WilliamsSSE.Paper.SplitIndex.classes
#check WilliamsSSE.Paper.SplitIndex.product
#check WilliamsSSE.Paper.SplitIndex.holes_eq
#check WilliamsSSE.Paper.SplitIndex.formula
#check WilliamsSSE.Paper.SplitIndex.renewal
#check WilliamsSSE.Paper.SplitIndex.opposite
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

-- Lemma 16.1 | Dilation at a common multiple
#check WilliamsSSE.Paper.Dilation.Multiple
#check WilliamsSSE.Paper.Dilation.all_zero
#check WilliamsSSE.Paper.Dilation.kills
#check WilliamsSSE.Paper.Theta.common
#check WilliamsSSE.Paper.Theta.multiple
#check WilliamsSSE.Paper.Theta.coefficientwise
#check WilliamsSSE.Paper.Theta.lcm_zero
#check WilliamsSSE.Paper.Dilation.Scalar.quotientEquiv
#check WilliamsSSE.Paper.Dilation.Scalar.pull
#check WilliamsSSE.Paper.Dilation.Scalar.lift_zero
#check WilliamsSSE.Paper.Dilation.Scalar.scalar
#check WilliamsSSE.Paper.Theta.lcm_character

-- Proposition 16.2 | Sharp annihilator of a primary component
#check WilliamsSSE.Paper.Dilation.sigma
#check WilliamsSSE.Paper.Dilation.action_spec
#check WilliamsSSE.Paper.Dilation.Annihilates
#check WilliamsSSE.Paper.Dilation.criterion
#check WilliamsSSE.Paper.Dilation.rotations
#check WilliamsSSE.Paper.Dilation.phase_formula
#check WilliamsSSE.Paper.Dilation.single_exchange
#check WilliamsSSE.Paper.Dilation.twice_two
#check WilliamsSSE.Paper.Dilation.top
#check WilliamsSSE.Paper.Dilation.necessary_four
#check WilliamsSSE.Paper.Dilation.weight
#check WilliamsSSE.Paper.Dilation.sharp

-- Corollary 16.3 | Divisibility of the characteristic determinant
#check WilliamsSSE.Paper.Dilation.away
#check WilliamsSSE.Paper.Spectral.spectral_zero
#check WilliamsSSE.Paper.Spectral.first_sharp
#check WilliamsSSE.Paper.Spectral.four_sharp
#check WilliamsSSE.Paper.Spectral.spectral_sharp

-- Proposition 16.4 | A uniform construction of all factorially many classes
#check WilliamsSSE.Paper.Factorial.family
#check WilliamsSSE.Paper.Factorial.exhaustive
#check WilliamsSSE.Paper.Factorial.euler
#check WilliamsSSE.Paper.Factorial.x_price
#check WilliamsSSE.Paper.Factorial.pair_size
#check WilliamsSSE.Paper.Factorial.first_eq
#check WilliamsSSE.Paper.Factorial.triple_lift
#check WilliamsSSE.Paper.Factorial.triple_high
#check WilliamsSSE.Paper.Factorial.zero_triple
#check WilliamsSSE.Paper.Factorial.all_size
#check WilliamsSSE.Paper.Factorial.rate_size
#check WilliamsSSE.Paper.Factorial.weight_size
#check WilliamsSSE.Paper.Factorial.many_size
#check WilliamsSSE.Paper.Factorial.scalar
#check WilliamsSSE.Paper.Factorial.numbered_lag
#check WilliamsSSE.Paper.Factorial.forward
#check WilliamsSSE.Paper.Factorial.representative
#check WilliamsSSE.Paper.SplitIndex.opposite
#check WilliamsSSE.Paper.Fast.Materialize.Through.iterate
#check WilliamsSSE.Paper.Fast.Materialize.triple
#check WilliamsSSE.Paper.Fast.Materialize.construct
#check WilliamsSSE.Paper.Fast.Materialize.input_injective
#check WilliamsSSE.Paper.Fast.Materialize.bit_bounds
#check WilliamsSSE.Paper.Fast.Materialize.bit_time
#check WilliamsSSE.Paper.Fast.Materialize.Label.code
#check WilliamsSSE.Paper.Fast.Materialize.Label.time
#check WilliamsSSE.Paper.Fast.Materialize.Label.specification
#check WilliamsSSE.Paper.Fast.Materialize.Label.unique
#check WilliamsSSE.Paper.Fast.Materialize.Label.stream_bound
#check WilliamsSSE.Paper.Fast.Materialize.Label.local_level
#check WilliamsSSE.Paper.Fast.Materialize.Label.local_bits

-- Equation (16.2) | Self-character of a product of cyclic factors
#check WilliamsSSE.Paper.Theta.chart_exists
#check WilliamsSSE.Paper.Theta.theta
#check WilliamsSSE.Paper.Theta.value
#check WilliamsSSE.Paper.Theta.Invertible
#check WilliamsSSE.Paper.Theta.relative_product
#check WilliamsSSE.Paper.Theta.product
#check WilliamsSSE.Paper.Theta.power
#check WilliamsSSE.Paper.Theta.product_sum

-- Example 16.5 | The primitive pair of orders nine and twenty-seven
#check WilliamsSSE.Paper.SmallGraphs.nine
#check WilliamsSSE.Paper.SmallGraphs.nine_factor
#check WilliamsSSE.Paper.SmallGraphs.quartic_evaluation
#check WilliamsSSE.Paper.SmallGraphs.quartic_unit
#check WilliamsSSE.Paper.SmallGraphs.nine_product
#check WilliamsSSE.Paper.SmallGraphs.height_nine
#check WilliamsSSE.Paper.SmallGraphs.odd9_support
#check WilliamsSSE.Paper.SmallGraphs.odd_label
#check WilliamsSSE.Paper.SmallGraphs.odd9
#check WilliamsSSE.Paper.SmallGraphs.nine_base
#check WilliamsSSE.Paper.SmallGraphs.Data.action
#check WilliamsSSE.Paper.SmallGraphs.short_nine
#check WilliamsSSE.Paper.SmallGraphs.group9
#check WilliamsSSE.Paper.SmallGraphs.nine_size
#check WilliamsSSE.Paper.SmallGraphs.nine_result

-- Example 16.6 | Three classes at period three
#check WilliamsSSE.Paper.SmallGraphs.ten
#check WilliamsSSE.Paper.SmallGraphs.ten_factor
#check WilliamsSSE.Paper.SmallGraphs.cubic_evaluation
#check WilliamsSSE.Paper.SmallGraphs.cubic_nonunit
#check WilliamsSSE.Paper.SmallGraphs.ten_product
#check WilliamsSSE.Paper.SmallGraphs.ten_inverse
#check WilliamsSSE.Paper.SmallGraphs.height_ten
#check WilliamsSSE.Paper.SmallGraphs.reverse_words
#check WilliamsSSE.Paper.SmallGraphs.plus10_support
#check WilliamsSSE.Paper.SmallGraphs.minus10_support
#check WilliamsSSE.Paper.SmallGraphs.plus_label
#check WilliamsSSE.Paper.SmallGraphs.minus_label
#check WilliamsSSE.Paper.SmallGraphs.digit_charge
#check WilliamsSSE.Paper.SmallGraphs.cycles
#check WilliamsSSE.Paper.SmallGraphs.third_quotient
#check WilliamsSSE.Paper.SmallGraphs.Data.action
#check WilliamsSSE.Paper.SmallGraphs.ten_result

-- Proposition 17.1 | Finite classes, isomorphisms and automorphism generators over an order
#check WilliamsSSE.Paper.Forms.Integral
#check WilliamsSSE.Paper.Forms.ProductBound
#check WilliamsSSE.Paper.Forms.semisimple
#check WilliamsSSE.Paper.Forms.covered
#check WilliamsSSE.Paper.Forms.classes
#check WilliamsSSE.Paper.Forms.findIso
#check WilliamsSSE.Paper.Forms.witness
#check WilliamsSSE.Paper.Forms.isomorphism
#check WilliamsSSE.Paper.Forms.generateAut
#check WilliamsSSE.Paper.Forms.automorphisms
#check WilliamsSSE.Paper.Forms.total_bits
#check WilliamsSSE.Paper.Forms.IntegralAction.products
#check WilliamsSSE.Paper.Forms.IntegralAction.lift_at
#check WilliamsSSE.Paper.Forms.IntegralAction.uniform
#check WilliamsSSE.Paper.Forms.IntegralAction.input
#check WilliamsSSE.Paper.Forms.IntegralAction.classification
#check WilliamsSSE.Paper.Forms.IntegralAction.decide
#check WilliamsSSE.Paper.Forms.IntegralAction.returns
#check WilliamsSSE.Paper.Forms.IntegralAction.generators
#check WilliamsSSE.Paper.Forms.IntegralAction.finite_family

-- Section 18.1 | Existence for signed stationary actions
#check WilliamsSSE.Signed.integral
#check WilliamsSSE.Bridge.Model
#check WilliamsSSE.Bridge.Charge
#check WilliamsSSE.Bridge.charge_exists
#check WilliamsSSE.Paper.Forward.signed_integral
#check WilliamsSSE.Paper.Stationary.StationaryIso.word
#check WilliamsSSE.Paper.Forward.signed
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

-- Section 18.2 | Finite sign and rotation sums, periodicity and interpolation
#check WilliamsSSE.Periods.Plan.value
#check WilliamsSSE.Periods.Plan.value_comp
#check WilliamsSSE.Periods.Plan.value_inverse
#check WilliamsSSE.SG.rotation
#check WilliamsSSE.SG.sign
#check WilliamsSSE.SG.twice
#check WilliamsSSE.SG.plan
#check WilliamsSSE.SG.aligned_zero
#check WilliamsSSE.SG.rule
#check WilliamsSSE.Paper.Sharp.period
#check WilliamsSSE.Paper.Sharp.sufficient
#check WilliamsSSE.Paper.Sharp.factorial_sufficient
#check WilliamsSSE.Paper.Sharp.two
#check WilliamsSSE.Paper.Sharp.three
#check WilliamsSSE.Paper.Sharp.common
#check WilliamsSSE.Paper.Sharp.separate_degree
#check WilliamsSSE.Paper.Sharp.sample_degree
#check WilliamsSSE.Paper.Sharp.sgmod
#check WilliamsSSE.Paper.Sharp.nonnegative
#check WilliamsSSE.Paper.Sharp.choose_signed
#check WilliamsSSE.Paper.Sharp.series
#check WilliamsSSE.Paper.Sharp.samples_needed
#check WilliamsSSE.Paper.Sharp.interpolate_grid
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
#check WilliamsSSE.Paper.Machine.Term.locality
#check WilliamsSSE.Paper.Machine.Term.nextRow_eq
#check WilliamsSSE.Paper.Machine.Term.primitive
#check WilliamsSSE.Paper.Machine.Can.primitive
#check WilliamsSSE.Paper.EdgeCoordinate.value
#check WilliamsSSE.Paper.EdgeCoordinate.primitive

-- Lemma 18.1 | Signed independence and decorated periodic data
#check Williams.StationaryTriangles.Same
#check Williams.StationaryTriangles.determined
#check Williams.StationaryTriangles.unique_sum
#check WilliamsSSE.Signed.integral
#check WilliamsSSE.Bridge.Charge
#check WilliamsSSE.Bridge.Charge.unique
#check WilliamsSSE.SG.triangle
#check WilliamsSSE.SG.natural
#check WilliamsSSE.Paper.Sharp.nonnegative
#check WilliamsSSE.Paper.Sharp.sgmod
#check WilliamsSSE.Paper.Sharp.interpolate_grid
#check WilliamsSSE.Paper.Decoration.Raw.price
#check WilliamsSSE.Paper.Decoration.Delayed.vector
#check WilliamsSSE.Paper.Forward.signed_integral
#check WilliamsSSE.Paper.Forward.signed
#check WilliamsSSE.Paper.Forward.decorated
#check WilliamsSSE.Paper.Transport.Path.sg

-- Proposition 18.2 | The size and the constant image by independent rotations
#check WilliamsSSE.Paper.Layers.zero_reading
#check WilliamsSSE.Paper.Layers.raise_relation
#check WilliamsSSE.Paper.Layers.no_relation
#check WilliamsSSE.Paper.Layers.top_order
#check WilliamsSSE.Paper.Layers.unique_digits
#check WilliamsSSE.Paper.Layers.exact_size
#check WilliamsSSE.Detection.constant
#check WilliamsSSE.Paper.Layers.constants
#check WilliamsSSE.Paper.Layers.full_image
#check WilliamsSSE.Paper.Forward.spins
#check WilliamsSSE.Paper.Forward.spin_add
#check WilliamsSSE.Paper.Forward.spin_card
#check WilliamsSSE.Paper.Forward.spin_value
#check WilliamsSSE.Paper.Forward.forced_zero
#check WilliamsSSE.Paper.Forward.spin_character

-- Theorem 18.3 | Sign-gyration in the forward column convention
#check WilliamsSSE.Paper.Transport.Recorded.intrinsic
#check WilliamsSSE.Paper.Transport.sg_comparison
#check WilliamsSSE.Paper.Forward.WordValue
#check WilliamsSSE.Paper.Forward.back
#check WilliamsSSE.Paper.Forward.symbols
#check WilliamsSSE.Paper.Forward.basis
#check WilliamsSSE.Paper.Forward.inverse
#check WilliamsSSE.Paper.Forward.comparison
#check WilliamsSSE.Paper.Forward.comparison_path
#check WilliamsSSE.Paper.Forward.aligned
#check WilliamsSSE.Paper.Forward.modulo
#check WilliamsSSE.Paper.Forward.realization
#check WilliamsSSE.Paper.Forward.primitive
#check WilliamsSSE.Paper.CharacterAlgorithm.unpack
#check WilliamsSSE.Paper.CharacterAlgorithm.Returns
#check WilliamsSSE.Paper.CharacterAlgorithm.packed_result
#check WilliamsSSE.Paper.CharacterAlgorithm.algorithm
#check WilliamsSSE.Paper.CharacterAlgorithm.Returns.word
#check WilliamsSSE.Paper.CharacterAlgorithm.Returns.comparison
#check WilliamsSSE.Paper.CharacterAlgorithm.Returns.class_formula

-- Lemma 18.4 | Every fitted companion height and common numbering
#check WilliamsSSE.Paper.Locality.Agree
#check WilliamsSSE.Paper.Locality.exact_level
#check WilliamsSSE.Paper.Locality.extend_height
#check WilliamsSSE.Paper.Locality.fitted
#check WilliamsSSE.Stack.toll
#check WilliamsSSE.Paper.Forward.endpoint
#check WilliamsSSE.Paper.Forward.endpoint_word
#check WilliamsSSE.Paper.Forward.aligned

-- Section 18.8 | Level two and the word of length eighteen
#check WilliamsSSE.Paper.LowPeriods.termA
#check WilliamsSSE.Paper.LowPeriods.termB
#check WilliamsSSE.Paper.LowPeriods.termC
#check WilliamsSSE.Paper.LowPeriods.kr
#check WilliamsSSE.Paper.LowPeriods.kr_natural
#check WilliamsSSE.Paper.LowPeriods.kim_roush
#check WilliamsSSE.Paper.LowPeriods.second_four
#check WilliamsSSE.Paper.RowTest.Echelon
#check WilliamsSSE.Paper.RowTest.Echelon.mul
#check WilliamsSSE.Paper.RowTest.Echelon.integral
#check WilliamsSSE.Paper.RowTest.OntoQ.surjective
#check WilliamsSSE.Paper.RowTest.Frame.basis
#check WilliamsSSE.Paper.RowTest.Image
#check WilliamsSSE.Paper.RowTest.History
#check WilliamsSSE.Paper.RowTest.History.lastBasis
#check WilliamsSSE.Paper.RowTest.Trace.history
#check WilliamsSSE.Paper.RowTest.Trace.chain
#check WilliamsSSE.Paper.RowTest.Ordinary27.record
#check WilliamsSSE.Paper.RowTest.nine_table

-- Section 18.9 | Level three, operation count and three numerical words
#check WilliamsSSE.Paper.LowPeriods.least_cycle
#check WilliamsSSE.Paper.LowPeriods.free_sum
#check WilliamsSSE.Paper.LowPeriods.five_cases
#check WilliamsSSE.Paper.LowPeriods.triple_equation
#check WilliamsSSE.Paper.LowPeriods.move_const_total
#check WilliamsSSE.Paper.LowPeriods.row_total
#check WilliamsSSE.Paper.LowPeriods.threeSum
#check WilliamsSSE.Paper.LowPeriods.three_natural
#check WilliamsSSE.Paper.LowPeriods.signed_three
#check WilliamsSSE.Paper.LowPeriods.third_nine
#check WilliamsSSE.Paper.LowPeriods.Arithmetic.Op
#check WilliamsSSE.Paper.LowPeriods.Arithmetic.Run
#check WilliamsSSE.Paper.LowPeriods.Arithmetic.Term
#check WilliamsSSE.Paper.LowPeriods.Arithmetic.suffix_step
#check WilliamsSSE.Paper.LowPeriods.Arithmetic.all_tails
#check WilliamsSSE.Paper.LowPeriods.Arithmetic.table_cost
#check WilliamsSSE.Paper.LowPeriods.Arithmetic.first_cost
#check WilliamsSSE.Paper.LowPeriods.Arithmetic.rest_cost
#check WilliamsSSE.Paper.LowPeriods.Arithmetic.charges
#check WilliamsSSE.Paper.LowPeriods.Arithmetic.charges_le
#check WilliamsSSE.Paper.LowPeriods.Arithmetic.total
#check WilliamsSSE.Paper.LowPeriods.Arithmetic.coordinate
#check WilliamsSSE.Paper.RowTest.periodThree_eq
#check WilliamsSSE.Paper.RowTest.OrdinaryZero.record
#check WilliamsSSE.Paper.RowTest.OrdinaryOne.record
#check WilliamsSSE.Paper.RowTest.OrdinaryTwo.record
#check WilliamsSSE.Paper.RowTest.ten_table

-- Corollary 18.5 | The Kim–Roush seven-state example
#check WilliamsSSE.Paper.Central.Classified
#check WilliamsSSE.Paper.Central.AllRealized
#check WilliamsSSE.Paper.Central.classification
#check WilliamsSSE.Paper.Central.Model7.A
#check WilliamsSSE.Paper.Central.Model7.B
#check WilliamsSSE.Paper.Central.Model7.forward
#check WilliamsSSE.Paper.Central.Model7.backward
#check WilliamsSSE.Paper.Central.Model7.crossA
#check WilliamsSSE.Paper.Central.Model7.crossB
#check WilliamsSSE.Paper.Central.Model7.delay_eq
#check WilliamsSSE.Paper.Central.Model7.cycles
#check WilliamsSSE.Paper.Central.Model7.short
#check WilliamsSSE.Paper.Central.Model7.tail
#check WilliamsSSE.Paper.Central.Model7.both_char
#check WilliamsSSE.Paper.Central.Model7.polynomial_eq
#check WilliamsSSE.Paper.Central.Model7.det_A
#check WilliamsSSE.Paper.Central.Model7.fixed
#check WilliamsSSE.Paper.Central.Model7.irreducible
#check WilliamsSSE.Paper.Central.Model7.real
#check WilliamsSSE.Paper.Central.Model7.forward_1
#check WilliamsSSE.Paper.Central.Model7.forward_2
#check WilliamsSSE.Paper.Central.Model7.forward_3
#check WilliamsSSE.Paper.Central.Model7.reverse_mod_1
#check WilliamsSSE.Paper.Central.Model7.reverse_mod_2
#check WilliamsSSE.Paper.Central.Model7.reverse_mod_3
#check WilliamsSSE.Paper.Central.Model7.all_determinants
#check WilliamsSSE.Paper.Central.Model7.simple_roots
#check WilliamsSSE.Paper.Central.Model7.array
#check WilliamsSSE.Paper.Central.Model7.minor_eq
#check WilliamsSSE.Paper.Central.Model7.table_det
#check WilliamsSSE.Paper.Central.Model7.residue_basis
#check WilliamsSSE.Paper.Central.Model7.ordered_rank
#check WilliamsSSE.Paper.RowTest.seven_bits
#check WilliamsSSE.Paper.Central.Model7.vanishing
#check WilliamsSSE.Paper.Central.Model7.result

-- Proposition 18.6 | Order and the binary pair of size five
#check WilliamsSSE.Paper.Central.Model5.A
#check WilliamsSSE.Paper.Central.Model5.B
#check WilliamsSSE.Paper.Central.Model5.binary
#check WilliamsSSE.Paper.Central.Model5.cycles
#check WilliamsSSE.Paper.Central.Model5.short
#check WilliamsSSE.Paper.Central.Model5.tail
#check WilliamsSSE.Paper.Central.Model5.forward
#check WilliamsSSE.Paper.Central.Model5.backward
#check WilliamsSSE.Paper.Central.Model5.crossA
#check WilliamsSSE.Paper.Central.Model5.crossB
#check WilliamsSSE.Paper.Central.Model5.returnPath
#check WilliamsSSE.Paper.Central.Model5.delay_eq
#check WilliamsSSE.Paper.Central.Model5.both_char
#check WilliamsSSE.Paper.Central.Model5.polynomial_eq
#check WilliamsSSE.Paper.Central.Model5.det_A
#check WilliamsSSE.Paper.Central.Model5.fixed
#check WilliamsSSE.Paper.Central.Model5.irreducible
#check WilliamsSSE.Paper.Central.Model5.real
#check WilliamsSSE.Paper.Central.Model5.qh
#check WilliamsSSE.Paper.Central.Model5.q_value
#check WilliamsSSE.Paper.Central.Model5.h_value
#check WilliamsSSE.Paper.Central.Model5.h_nonneg
#check WilliamsSSE.Paper.Central.Model5.simple_roots
#check WilliamsSSE.Paper.Central.Model5.entry0_0
#check WilliamsSSE.Paper.Central.Model5.entry0_1
#check WilliamsSSE.Paper.Central.Model5.entry1_0
#check WilliamsSSE.Paper.Central.Model5.entry1_1
#check WilliamsSSE.Paper.Central.Model5.minor_eq
#check WilliamsSSE.Paper.Central.Model5.residue_basis
#check WilliamsSSE.Paper.Central.Model5.ordered_rank
#check WilliamsSSE.Paper.RowTest.five_terms
#check WilliamsSSE.Paper.Central.Model5.sign_needed
#check WilliamsSSE.Paper.Central.Model5.vanishing
#check WilliamsSSE.Paper.Central.Model5.result

-- Remark 18.7 | The general residue test
#check WilliamsSSE.Paper.Central.Criteria.embedding
#check WilliamsSSE.Paper.Central.Criteria.injective
#check WilliamsSSE.Paper.Central.Criteria.degree
#check WilliamsSSE.Paper.Central.Criteria.unit_bound
#check WilliamsSSE.Paper.Central.Criteria.torsion_free
#check WilliamsSSE.Paper.Central.Criteria.torsion
#check WilliamsSSE.Paper.Central.Criteria.ordered_free
#check WilliamsSSE.Paper.Central.Criteria.adjust
#check WilliamsSSE.Paper.Central.Criteria.retract
#check WilliamsSSE.Paper.Central.Criteria.dichotomy
#check WilliamsSSE.Paper.Central.Criteria.Powers
#check WilliamsSSE.Paper.Central.Criteria.project_eq
#check WilliamsSSE.Paper.Central.Criteria.sign_survives
#check WilliamsSSE.Paper.Central.Criteria.rank_signed
#check WilliamsSSE.Paper.Central.Criteria.rank_bound
#check WilliamsSSE.Paper.Central.Criteria.Simple
#check WilliamsSSE.Paper.Central.Criteria.eigenline
#check WilliamsSSE.Paper.Central.Criteria.line_action
#check WilliamsSSE.Paper.Central.Criteria.size
#check WilliamsSSE.Paper.Central.Criteria.rootTest_eq
#check WilliamsSSE.Paper.Central.Criteria.minor
#check WilliamsSSE.Paper.Central.Criteria.sample_basis
#check WilliamsSSE.Paper.Central.Criteria.Complete.generates
#check WilliamsSSE.Paper.Central.Criteria.signed_and_ordered

-- Proposition 19.1 | Pivot comparison for the inverse arrow
#check WilliamsSSE.Paper.TriangleSymbol.exact_crossing
#check WilliamsSSE.Paper.SchurLift.price_formula
#check WilliamsSSE.Paper.Sorting.endpoint
#check WilliamsSSE.Paper.Transport.pairSum
#check WilliamsSSE.Paper.Transport.crossingSum
#check WilliamsSSE.Paper.Transport.endpoint
#check WilliamsSSE.Paper.Transport.evaluation
#check WilliamsSSE.Paper.Transport.exact_pivot
#check WilliamsSSE.Paper.Forward.one_step
#check WilliamsSSE.Paper.Forward.vertexPair_eq
#check WilliamsSSE.Paper.Forward.vertex
#check WilliamsSSE.Paper.Forward.pivot
#check WilliamsSSE.Paper.Forward.pivot_symbol
#check WilliamsSSE.Paper.Forward.prescribed_inverse
#check WilliamsSSE.Paper.Forward.pivot_exact

-- Proposition 19.2 | Sharp moduli for symbols and pivots
#check WilliamsSSE.Paper.Residues.radical
#check WilliamsSSE.Paper.Residues.bound
#check WilliamsSSE.Paper.Residues.common
#check WilliamsSSE.Paper.Residues.Permitted
#check WilliamsSSE.Paper.Residues.digit
#check WilliamsSSE.Paper.Residues.divisible
#check WilliamsSSE.Paper.Residues.upper
#check WilliamsSSE.Paper.Residues.Uniform.terminal
#check WilliamsSSE.Paper.Residues.Terminal.forces
#check WilliamsSSE.Paper.Residues.exact_modulus
#check WilliamsSSE.Paper.Residues.common_iff
#check WilliamsSSE.Paper.Scan.Equivalent
#check WilliamsSSE.Paper.Scan.StableAt
#check WilliamsSSE.Paper.Scan.stable
#check WilliamsSSE.Paper.Scan.horner
#check WilliamsSSE.Paper.Scan.StableAt.terminal
#check WilliamsSSE.Paper.Scan.exact_modulus
#check WilliamsSSE.Paper.Scan.common_iff
#check WilliamsSSE.Paper.Coefficients.coefficients
#check WilliamsSSE.Paper.Coefficients.divides_iff
#check WilliamsSSE.Paper.Coefficients.OnPolynomials
#check WilliamsSSE.Paper.Coefficients.polynomial_iff
#check WilliamsSSE.Paper.Coefficients.exact_precision
#check WilliamsSSE.Paper.Coefficients.common_precision

-- Corollary 19.3 | Actual reduction on the relative groups
#check WilliamsSSE.Paper.Coefficients.dropPrimes
#check WilliamsSSE.Paper.Coefficients.Product
#check WilliamsSSE.Paper.Coefficients.pi
#check WilliamsSSE.Paper.Coefficients.kernel
#check WilliamsSSE.Paper.Coefficients.criterion
#check WilliamsSSE.Paper.Coefficients.onto_pi
#check WilliamsSSE.Paper.Coefficients.onto_reduceH
#check WilliamsSSE.Paper.Coefficients.Series
#check WilliamsSSE.Paper.Coefficients.seriesEquiv
#check WilliamsSSE.Paper.Coefficients.relativeSeries
#check WilliamsSSE.Paper.Coefficients.transport
#check WilliamsSSE.Paper.Coefficients.coordinateIso
#check WilliamsSSE.Paper.Coefficients.quotient
#check WilliamsSSE.Paper.Coefficients.coefficient_map
#check WilliamsSSE.Paper.Coefficients.standard_symbols
#check WilliamsSSE.Paper.Coefficients.arrow_word
#check WilliamsSSE.Paper.Coefficients.arrow_formula
#check WilliamsSSE.Paper.Coefficients.hbar_symbol
#check WilliamsSSE.Paper.Coefficients.reduced_here
#check WilliamsSSE.Paper.Coefficients.reduced_off
#check WilliamsSSE.Paper.Coefficients.hbar_order
#check WilliamsSSE.Paper.Coefficients.arrow_iff
#check WilliamsSSE.Paper.Coefficients.minimum
#check WilliamsSSE.Paper.Coefficients.all_one

-- Theorem 20.1 | Polynomial bit time for a prescribed rectangle
#check Williams.PositiveDelay.Requested
#check WilliamsSSE.Paper.Prescription.requested_iff
#check WilliamsSSE.Paper.Prescription.verify_iff
#check WilliamsSSE.Paper.Prescription.correct_relabel
#check WilliamsSSE.Paper.Fast.Stair.good
#check WilliamsSSE.Paper.Fast.Entries.requested
#check WilliamsSSE.Paper.Fast.tripleCode
#check WilliamsSSE.Paper.Fast.triple_injective
#check WilliamsSSE.Paper.Fast.tripleSize
#check WilliamsSSE.Paper.Fast.triple_bits
#check WilliamsSSE.Paper.Fast.Length.triple_low
#check WilliamsSSE.Paper.Fast.requested
#check WilliamsSSE.Paper.Machine.Bit.Device
#check WilliamsSSE.Paper.Machine.Bit.Track
#check WilliamsSSE.Paper.Fast.Spent
#check WilliamsSSE.Paper.Fast.Polytime
#check WilliamsSSE.Paper.Fast.requested_time
#check WilliamsSSE.Paper.Fast.Length.requested_bits
#check WilliamsSSE.Paper.Fast.LocalTime
#check WilliamsSSE.Paper.Fast.Polytime.local_time
#check WilliamsSSE.Paper.Fast.BitTime
#check WilliamsSSE.Paper.Fast.Polytime.on_bits
#check WilliamsSSE.Paper.Fast.BitTest
#check WilliamsSSE.Paper.Fast.BitTime.test
#check WilliamsSSE.Paper.Fast.requested_local
#check WilliamsSSE.Paper.Fast.stationary_local

-- Lemma 20.2 | Polynomial bit time for pivot evaluation and the zero test
#check WilliamsSSE.Paper.Fast.Route.Letter
#check WilliamsSSE.Paper.Fast.Route.Runs
#check WilliamsSSE.Paper.Fast.Route.fees
#check WilliamsSSE.Paper.Fast.Route.price_mod
#check WilliamsSSE.Paper.Fast.Route.price_zero
#check WilliamsSSE.Paper.Fast.Route.Packet.code
#check WilliamsSSE.Paper.Fast.Route.Packet.size
#check WilliamsSSE.Paper.Fast.Route.Packet.injective
#check WilliamsSSE.Paper.Fast.Route.Packet.bits
#check WilliamsSSE.Paper.Fast.Length.packet_low
#check WilliamsSSE.Paper.Fast.Route.Report.code
#check WilliamsSSE.Paper.Fast.Route.Report.injective
#check WilliamsSSE.Paper.Fast.Route.Packet.relations
#check WilliamsSSE.Paper.Fast.Route.Packet.class_correct
#check WilliamsSSE.Paper.Fast.Route.Packet.correct
#check WilliamsSSE.Paper.Fast.Entries.pivotSeries
#check WilliamsSSE.Paper.Fast.Entries.endpoint
#check WilliamsSSE.Paper.Fast.Route.Packet.report_read
#check WilliamsSSE.Paper.Fast.Route.report_time
#check WilliamsSSE.Paper.Fast.Route.zero_time
#check WilliamsSSE.Paper.Fast.Length.report_bits
#check WilliamsSSE.Paper.Fast.Length.zero_bits
#check WilliamsSSE.Paper.Fast.report_local
#check WilliamsSSE.Paper.Fast.zero_local

-- Section 20.2 | Fixed signed stationary invertibility
#check WilliamsSSE.Paper.Stationary.Prescribed
#check WilliamsSSE.Paper.Stationary.Prescribed.lag
#check WilliamsSSE.Paper.Stationary.from_lag
#check WilliamsSSE.Paper.Stationary.fixed_lag_iff
#check WilliamsSSE.Paper.IntegerAlgorithm.inverseFor
#check WilliamsSSE.Paper.IntegerAlgorithm.stationary
#check WilliamsSSE.Paper.IntegerAlgorithm.stationary_iff
#check WilliamsSSE.Paper.Fast.Entries.inverseFor
#check WilliamsSSE.Paper.Fast.Entries.stationary
#check WilliamsSSE.Paper.Fast.stationary_time
#check WilliamsSSE.Paper.Fast.Length.stationary_bits

-- Section 20.2, exact product | Signed word of twice the lag with literal forward product
#check WilliamsSSE.Paper.ImageBasis.Layer
#check WilliamsSSE.Paper.ImageBasis.Layer.factor
#check WilliamsSSE.Paper.ImageBasis.in_box
#check WilliamsSSE.Paper.ImageBasis.rank_height
#check WilliamsSSE.Paper.ImageBasis.bounded_basis
#check WilliamsSSE.Paper.ImageBasis.scaled
#check WilliamsSSE.Paper.ImageBasis.coordinate
#check WilliamsSSE.Paper.ImageBasis.choose_layer
#check WilliamsSSE.Paper.ImageBasis.ladder
#check WilliamsSSE.Paper.ImageBasis.dual_layer
#check WilliamsSSE.Paper.ImageBasis.Path
#check WilliamsSSE.Paper.ImageBasis.literal
#check WilliamsSSE.Paper.ImageBasis.bounded_literal
#check WilliamsSSE.Paper.ImageBasis.Written
#check WilliamsSSE.Paper.ImageBasis.Written.runs
#check WilliamsSSE.Paper.ImageBasis.Written.charged
#check WilliamsSSE.Paper.ImageBasis.string_injective
#check WilliamsSSE.Paper.ImageBasis.list_size

-- Section 20.2, intermediate bases | The image basis algorithm and the two chains of bases
#check WilliamsSSE.Paper.Fast.ColumnBasis.lift_project
#check WilliamsSSE.Paper.Fast.ColumnBasis.divisor_ne
#check WilliamsSSE.Paper.Fast.ColumnBasis.initial_span
#check WilliamsSSE.Paper.Fast.ColumnBasis.exchange_span
#check WilliamsSSE.Paper.Fast.ColumnBasis.halves
#check WilliamsSSE.Paper.Fast.ColumnBasis.clear_zero
#check WilliamsSSE.Paper.Fast.ColumnBasis.triangular_correct
#check WilliamsSSE.Paper.Fast.ColumnBasis.basis_correct
#check WilliamsSSE.Paper.Fast.Entries.basis
#check WilliamsSSE.Paper.Fast.Stair.middle_ok
#check WilliamsSSE.Paper.Fast.Stair.between_ok
#check WilliamsSSE.Paper.Fast.Stair.solve_ok
#check WilliamsSSE.Paper.Fast.Stair.rise_ok
#check WilliamsSSE.Paper.Fast.Stair.fall_ok
#check WilliamsSSE.Paper.Fast.Stair.literal
#check WilliamsSSE.Paper.Fast.Stair.total_time

-- Section 20.3 | The primitive comparison and the Perron sign test
#check WilliamsSSE.Paper.Primitive.positive
#check WilliamsSSE.Paper.Primitive.twice
#check WilliamsSSE.Paper.Primitive.rounds
#check WilliamsSSE.Paper.Primitive.large
#check WilliamsSSE.Paper.Primitive.quadratic_tail
#check WilliamsSSE.Paper.Oscillation.Normal
#check WilliamsSSE.Paper.Oscillation.normal
#check WilliamsSSE.Paper.PerronTest.above_iff
#check WilliamsSSE.Paper.PerronTest.enclose
#check WilliamsSSE.Paper.PerronTest.Approx
#check WilliamsSSE.Paper.PerronTest.Approx.det
#check WilliamsSSE.Paper.PerronTest.Approx.decide_sign
#check WilliamsSSE.Paper.IntegralDet.determinant_eq
#check WilliamsSSE.Paper.IntegralDet.verified
#check WilliamsSSE.Paper.Fast.Entries.det
#check WilliamsSSE.Paper.PerronTest.dot_test
#check WilliamsSSE.Paper.PerronTest.column_test
#check WilliamsSSE.Paper.Fast.Perron.sign_eq
#check WilliamsSSE.Paper.Fast.Perron.primitive
#check WilliamsSSE.Paper.Fast.Perron.by_bits
#check WilliamsSSE.Paper.Fast.Perron.sign_time
#check WilliamsSSE.Paper.Prescription.comparison
#check WilliamsSSE.Paper.Fast.Stair.primitive_iff
#check WilliamsSSE.Paper.Fast.Stair.test_iff
#check WilliamsSSE.Paper.PerronTest.inverse_solves
#check WilliamsSSE.Paper.PerronTest.inverse_positive
#check WilliamsSSE.Paper.PerronTest.inverse_iff
#check WilliamsSSE.Paper.PerronTest.test_inverse

-- Section 20.4 | Signed stabilization, transient deletion and component queries
#check WilliamsSSE.Paper.Prescription.admissible
#check WilliamsSSE.Paper.Prescription.lift_iff
#check WilliamsSSE.Paper.Prescription.deletion_bound
#check WilliamsSSE.Paper.Prescription.Growth.delete
#check WilliamsSSE.Paper.Prescription.Stage.sizes
#check WilliamsSSE.Paper.Prescription.label_decreases
#check WilliamsSSE.Paper.Prescription.available
#check WilliamsSSE.Paper.Prescription.early_label
#check WilliamsSSE.Paper.Prescription.transfer_eq
#check WilliamsSSE.Paper.Prescription.class_level
#check WilliamsSSE.Paper.Prescription.one_query
#check WilliamsSSE.Paper.Prescription.representative_least
#check Williams.PositiveDelay.computed_phases
#check WilliamsSSE.Paper.Prescription.period_cap
#check WilliamsSSE.Paper.Prescription.phase_power
#check WilliamsSSE.Paper.Prescription.diagonal
#check WilliamsSSE.Paper.Prescription.Admissible.corner
#check WilliamsSSE.Paper.Prescription.one_iff
#check WilliamsSSE.Paper.Prescription.classes_iff
#check WilliamsSSE.Paper.Prescription.remove_iff
#check WilliamsSSE.Paper.Fast.Reduction.Problem.Sized.run
#check WilliamsSSE.Paper.Fast.Reduction.Problem.computed
#check WilliamsSSE.Paper.Fast.Reduction.Ready.remove

-- Theorem 20.3 | Orbit entry in polynomial bit time and a uniform bound for a witness
#check WilliamsSSE.Paper.Orbit.Input
#check WilliamsSSE.Paper.Orbit.Screen
#check WilliamsSSE.Paper.Orbit.Input.local_result
#check WilliamsSSE.Paper.Orbit.Input.criterion
#check WilliamsSSE.Paper.Orbit.Input.full
#check WilliamsSSE.Paper.Orbit.Input.deadline
#check WilliamsSSE.Paper.Orbit.stop_bits
#check WilliamsSSE.Paper.Orbit.polynomial_polynomial
#check WilliamsSSE.Paper.Orbit.orbit
#check WilliamsSSE.Paper.IntegerAlgorithm.orbitPossible_iff
#check WilliamsSSE.Paper.Fast.OrbitInput
#check WilliamsSSE.Paper.Fast.reachesCone
#check WilliamsSSE.Paper.Fast.orbit_injective
#check WilliamsSSE.Paper.Fast.orbit_bits
#check WilliamsSSE.Paper.Fast.Length.orbit_low
#check WilliamsSSE.Paper.Fast.orbit_machine
#check WilliamsSSE.Paper.Fast.orbit_time
#check WilliamsSSE.Paper.Fast.Witness.orbit
#check WilliamsSSE.Paper.Fast.orbit_local

-- Equation (20.3) | Extended positive limits on a returned component
#check WilliamsSSE.Paper.Orbit.Return
#check WilliamsSSE.Paper.Orbit.positive_inside
#check WilliamsSSE.Paper.Orbit.class_edge
#check WilliamsSSE.Paper.Orbit.Below.subsequence
#check WilliamsSSE.Paper.Orbit.phaseAt
#check WilliamsSSE.Paper.Orbit.scalarSeq
#check WilliamsSSE.Paper.Orbit.Drift.rising
#check WilliamsSSE.Paper.Orbit.EventuallyNonnegative
#check WilliamsSSE.Paper.Orbit.EventuallyZero
#check WilliamsSSE.Paper.Orbit.PositiveLimit
#check WilliamsSSE.Paper.Orbit.Rising.positive_iff
#check WilliamsSSE.Paper.Orbit.zero_criterion
#check WilliamsSSE.Paper.Orbit.zeros
#check WilliamsSSE.Paper.Orbit.Accept
#check WilliamsSSE.Paper.Orbit.phase_test
#check WilliamsSSE.Paper.Orbit.phase_limit
#check WilliamsSSE.Paper.Orbit.Input.phase_limit

-- Equation (20.4) | The least recurrence, Lyapunov alternative and finite quotient
#check WilliamsSSE.Paper.Orbit.Kills.least
#check WilliamsSSE.Paper.Orbit.Least.det
#check WilliamsSSE.Paper.Orbit.Recurs.singular
#check WilliamsSSE.Paper.Orbit.Least.scan_eq
#check WilliamsSSE.Paper.Orbit.Kills.read
#check WilliamsSSE.Paper.Orbit.Least.advance
#check WilliamsSSE.Paper.Orbit.Least.represents
#check WilliamsSSE.Paper.Orbit.Test
#check WilliamsSSE.Paper.Orbit.Vanishes.test
#check WilliamsSSE.Paper.Orbit.Test.excludes
#check WilliamsSSE.Paper.Orbit.alternative
#check WilliamsSSE.Paper.Orbit.criterion
#check WilliamsSSE.Paper.Orbit.denominator
#check WilliamsSSE.Paper.Orbit.conserved
#check WilliamsSSE.Paper.Orbit.corrected_limit
#check WilliamsSSE.Paper.Orbit.limit_real
#check WilliamsSSE.Paper.Orbit.Least.limit_quotient
#check WilliamsSSE.Paper.Orbit.limits
#check WilliamsSSE.Paper.Orbit.inspect_limit
#check WilliamsSSE.Paper.Orbit.inspect_eq

-- Section 20.5, algebraic bounds | Exact arithmetic and root separation in the scalar test
#check WilliamsSSE.Paper.Orbit.integer_lower
#check WilliamsSSE.Paper.Orbit.spectral_upper
#check WilliamsSSE.Paper.Orbit.Rep.tensor
#check WilliamsSSE.Paper.Orbit.Rep.normSquare
#check WilliamsSSE.Paper.Orbit.Rep.distance
#check WilliamsSSE.Paper.Orbit.ratio_gap
#check WilliamsSSE.Paper.Orbit.split_spectrum
#check WilliamsSSE.Paper.Orbit.normal_row
#check WilliamsSSE.Paper.Orbit.record
#check WilliamsSSE.Paper.Orbit.Recorded.limit_low
#check WilliamsSSE.Paper.Orbit.Recorded.control
#check WilliamsSSE.Paper.Orbit.data
#check WilliamsSSE.Paper.Orbit.principal
#check WilliamsSSE.Paper.PerronTest.unique_sol
#check WilliamsSSE.Paper.PerronTest.unique_hermitian
#check WilliamsSSE.Paper.PerronTest.solution_approx
#check WilliamsSSE.Paper.PerronTest.stability_iff
#check WilliamsSSE.Paper.PerronTest.Observed.border_det
#check WilliamsSSE.Paper.PerronTest.Observed.judge_iff
#check WilliamsSSE.Paper.PerronTest.scalar_test
#check WilliamsSSE.Paper.IntegerAlgorithm.assess_eq
#check WilliamsSSE.Paper.IntegerAlgorithm.compute_eq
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

-- Equation (20.5) | Past mass and quantitative crossing times
#check WilliamsSSE.Paper.Orbit.backward
#check WilliamsSSE.Paper.Orbit.moment
#check WilliamsSSE.Paper.Orbit.unweighted
#check WilliamsSSE.Paper.Orbit.unsteady
#check WilliamsSSE.Paper.Orbit.averaged
#check WilliamsSSE.Paper.Orbit.transfer
#check WilliamsSSE.Paper.Orbit.spacings
#check WilliamsSSE.Paper.Orbit.spacing_bound
#check WilliamsSSE.Paper.Orbit.Controlled.past
#check WilliamsSSE.Paper.Orbit.weights_bound
#check WilliamsSSE.Paper.Orbit.persistent
#check WilliamsSSE.Paper.Orbit.inverse_formula
#check WilliamsSSE.Paper.Orbit.Controlled.dense
#check WilliamsSSE.Paper.Orbit.Persistent.repeat
#check WilliamsSSE.Paper.Orbit.future
#check WilliamsSSE.Paper.Orbit.Controlled.fill
#check WilliamsSSE.Paper.Orbit.Controlled.divergent_time
#check WilliamsSSE.Paper.Orbit.Controlled.stable_time
#check WilliamsSSE.Paper.Orbit.Controlled.delay
#check WilliamsSSE.Paper.Orbit.Controlled.polynomial

-- Section 20.5, lifting and iteration | Contraction, positive columns and rank induction
#check WilliamsSSE.Paper.Oscillation.Data.lower
#check WilliamsSSE.Paper.Oscillation.Data.upper
#check WilliamsSSE.Paper.Oscillation.Data.contract
#check WilliamsSSE.Paper.Oscillation.decay
#check WilliamsSSE.Paper.Orbit.positive_observation
#check WilliamsSSE.Paper.Orbit.reaches
#check WilliamsSSE.Paper.Orbit.crossing_positive
#check WilliamsSSE.Paper.Orbit.phase_complete
#check WilliamsSSE.Paper.Orbit.finish_scale
#check WilliamsSSE.Paper.Orbit.depth_le
#check WilliamsSSE.Paper.Orbit.Below.transient
#check WilliamsSSE.Paper.Orbit.Input.raise
#check WilliamsSSE.Paper.Orbit.Input.rate
#check WilliamsSSE.Paper.Orbit.stop
#check WilliamsSSE.Paper.Orbit.Input.full

-- Corollary 20.4 | Polynomial decision for the existence of a nonnegative forward delay and a positive lag
#check WilliamsSSE.Paper.PosLag.At
#check WilliamsSSE.Paper.PosLag.Possible
#check WilliamsSSE.Paper.PosLag.At.clear
#check WilliamsSSE.Paper.PosLag.At.signed
#check WilliamsSSE.Paper.PosLag.choose_pivot
#check WilliamsSSE.Paper.PosLag.PivotData.signed
#check WilliamsSSE.Paper.PosLag.criterion
#check WilliamsSSE.Paper.PosLag.bounded
#check WilliamsSSE.Paper.PosLag.designated
#check WilliamsSSE.Paper.IntegerAlgorithm.lagPossible_iff
#check WilliamsSSE.Paper.Fast.lagged
#check WilliamsSSE.Paper.Fast.lag_time
#check WilliamsSSE.Paper.Fast.Length.lag_bits
#check WilliamsSSE.Paper.Fast.Witness.delay_lag
#check WilliamsSSE.Paper.Words.Delay.Shear.exact_range
#check WilliamsSSE.Paper.Fast.Witness.shear_size
#check WilliamsSSE.Paper.Fast.Witness.shear_delays
#check WilliamsSSE.Paper.Fast.Witness.shear_lags
#check WilliamsSSE.Paper.Fast.Witness.exponential
#check WilliamsSSE.Paper.Fast.lag_local

-- Proposition 20.5 | An exponential minimum lag and minimum length
#check WilliamsSSE.Paper.Words.Long.G
#check WilliamsSSE.Paper.Words.Long.full
#check WilliamsSSE.Paper.Words.Long.loops
#check WilliamsSSE.Paper.Words.Long.path_series
#check WilliamsSSE.Paper.Words.Long.shape
#check WilliamsSSE.Paper.Words.Long.row_coefficients
#check WilliamsSSE.Paper.Words.Long.force
#check WilliamsSSE.Paper.Words.Long.lower
#check WilliamsSSE.Paper.Words.Long.remove_rs
#check WilliamsSSE.Paper.Words.Long.remove_sr
#check WilliamsSSE.Paper.Words.Long.short
#check WilliamsSSE.Paper.Words.Long.upper
#check WilliamsSSE.Paper.Words.Long.base_growth
#check WilliamsSSE.Paper.Words.Long.shifted_entries
#check WilliamsSSE.Paper.Words.Long.shifted_blocks
#check WilliamsSSE.Paper.Words.Language.Legal
#check WilliamsSSE.Paper.Words.Language.blocks
#check WilliamsSSE.Paper.Words.Language.block_count
#check WilliamsSSE.Paper.Words.Language.EntropyZero
#check WilliamsSSE.Paper.Words.Long.language_entropy
#check WilliamsSSE.Paper.Words.Long.exact_paths
#check WilliamsSSE.Paper.Words.Long.exponential

-- Theorem 20.6 | All pairs of products for a word of given length
#check WilliamsSSE.Paper.Words.Products
#check WilliamsSSE.Paper.Strip.Diagram
#check WilliamsSSE.Paper.Strip.diagrams
#check WilliamsSSE.Paper.Strip.limited
#check WilliamsSSE.Paper.Strip.ceiling
#check WilliamsSSE.Paper.Strip.Pattern.families
#check WilliamsSSE.Paper.Strip.Pattern.families_iff
#check WilliamsSSE.Paper.LinearSets.Form.push_iff
#check WilliamsSSE.Paper.LinearSets.solve_iff
#check WilliamsSSE.Paper.Strip.listings
#check WilliamsSSE.Paper.Strip.productsAt
#check WilliamsSSE.Paper.Strip.semilinear
#check WilliamsSSE.Paper.LinearSets.Span.linear
#check WilliamsSSE.Paper.Words.inspect
#check WilliamsSSE.Paper.Words.unique_pair
#check WilliamsSSE.Paper.Words.recovered
#check WilliamsSSE.Paper.Words.familyPoint
#check WilliamsSSE.Paper.Words.represented
#check WilliamsSSE.Paper.Words.produce
#check WilliamsSSE.Paper.Words.produce_spec
#check WilliamsSSE.Paper.Words.exact_pair

-- Equation (20.6) | Level graphs, boundary products and retention
#check WilliamsSSE.Paper.Strip.Diagram
#check WilliamsSSE.Paper.Strip.Diagram.balance
#check WilliamsSSE.Paper.Strip.Diagram.front
#check WilliamsSSE.Paper.Strip.Diagram.rear
#check WilliamsSSE.Paper.Strip.Diagram.push
#check WilliamsSSE.Paper.Strip.diagrams
#check WilliamsSSE.Paper.Strip.Diagram.products
#check WilliamsSSE.Paper.Strip.Marks.trim
#check WilliamsSSE.Paper.Strip.Marks.trim_front
#check WilliamsSSE.Paper.Strip.Marks.trim_rear
#check WilliamsSSE.Paper.Strip.Marks.active_all
#check WilliamsSSE.Paper.Strip.Marks.next

-- Section 20.7, return bounds | Bounds from a return to one side or the other
#check WilliamsSSE.Paper.Strip.Diagram.go
#check WilliamsSSE.Paper.Strip.Diagram.come
#check WilliamsSSE.Paper.Strip.Diagram.bounce
#check WilliamsSSE.Paper.Strip.Diagram.returns
#check WilliamsSSE.Paper.Strip.Diagram.charge_sum
#check WilliamsSSE.Paper.Strip.Diagram.vertex_bound
#check WilliamsSSE.Paper.Strip.Diagram.up_bound
#check WilliamsSSE.Paper.Strip.Diagram.down_bound
#check WilliamsSSE.Paper.Strip.Diagram.flip
#check WilliamsSSE.Paper.Strip.Diagram.dual
#check WilliamsSSE.Paper.Strip.Marks.light_commute
#check WilliamsSSE.Paper.Strip.reorder
#check WilliamsSSE.Paper.Strip.short_route
#check WilliamsSSE.Paper.Strip.Marks.bound_light
#check WilliamsSSE.Paper.Strip.Marks.small_rank
#check WilliamsSSE.Paper.Strip.Marks.increase

-- Section 20.7, bounded generation | The stated recursion for a finite box of integral solutions
#check WilliamsSSE.Paper.Cone.value
#check WilliamsSSE.Paper.Cone.singleCap
#check WilliamsSSE.Paper.Cone.small_pair
#check WilliamsSSE.Paper.Cone.positive_chunk
#check WilliamsSSE.Paper.Cone.chunk
#check WilliamsSSE.Paper.Cone.build
#check WilliamsSSE.Paper.Cone.solves
#check WilliamsSSE.Paper.Cone.mix
#check WilliamsSSE.Paper.Cone.Made
#check WilliamsSSE.Paper.Cone.next
#check WilliamsSSE.Paper.Cone.cap
#check WilliamsSSE.Paper.Cone.adjoin
#check WilliamsSSE.Paper.Cone.bounded

-- Section 20.7, vertex splitting | Splitting the intermediate vertices with bounded columns
#check WilliamsSSE.Paper.Strip.budget
#check WilliamsSSE.Paper.Strip.cost
#check WilliamsSSE.Paper.Strip.Layered.columnCap
#check WilliamsSSE.Paper.Strip.Layered.layerCap
#check WilliamsSSE.Paper.Strip.Layered.enlarge
#check WilliamsSSE.Paper.Strip.schedule
#check WilliamsSSE.Paper.Strip.ceiling
#check WilliamsSSE.Paper.Strip.Layered.expansion
#check WilliamsSSE.Paper.Strip.Layered.patch_exists
#check WilliamsSSE.Paper.Strip.Layered.Patch.count_new
#check WilliamsSSE.Paper.Strip.Layered.Patch.facR
#check WilliamsSSE.Paper.Strip.Layered.Patch.facS
#check WilliamsSSE.Paper.Strip.Layered.Patch.balanced
#check WilliamsSSE.Paper.Strip.Layered.Patch.keeps_front
#check WilliamsSSE.Paper.Strip.Layered.Patch.keeps_rear
#check WilliamsSSE.Paper.Strip.Layered.run
#check WilliamsSSE.Paper.Strip.Layered.limit
#check WilliamsSSE.Paper.Strip.limited

-- Section 20.7, final system | Evaluation of the remaining variable arrows and the homogeneous slice
#check WilliamsSSE.Paper.Strip.Arrow.mul
#check WilliamsSSE.Paper.Strip.Arrow.mul_eval
#check WilliamsSSE.Paper.Strip.Arrow.power_eval
#check WilliamsSSE.Paper.Strip.Limited.frame
#check WilliamsSSE.Paper.Strip.Limited.captures
#check WilliamsSSE.Paper.Strip.Pattern.equates
#check WilliamsSSE.Paper.Strip.Pattern.out_eval
#check WilliamsSSE.Paper.LinearSets.generated
#check WilliamsSSE.Paper.LinearSets.slice_iff
#check WilliamsSSE.Paper.LinearSets.Form.push_iff
#check WilliamsSSE.Paper.LinearSets.solve_iff
#check WilliamsSSE.Paper.Strip.Pattern.sound
#check WilliamsSSE.Paper.Strip.Pattern.families_iff

-- Corollary 20.7 | A shortest word and the least delay at that length
#check WilliamsSSE.Paper.Words.productsDec
#check WilliamsSSE.Paper.Words.forwardDec
#check WilliamsSSE.Paper.Words.lengthDec
#check WilliamsSSE.Paper.Words.Delay.fitsDec
#check WilliamsSSE.Paper.Words.Delay.possibleDec
#check WilliamsSSE.Paper.Words.Delay.delay_none
#check WilliamsSSE.Paper.Words.Delay.delay_some
#check WilliamsSSE.Paper.Recognize.general_lengths
#check WilliamsSSE.Paper.Recognize.at_some_length
#check WilliamsSSE.Paper.Words.shortest
#check WilliamsSSE.Paper.Words.shortest_none
#check WilliamsSSE.Paper.Words.shortest_ok
#check WilliamsSSE.Paper.Words.Delay.Prescribes
#check WilliamsSSE.Paper.Words.Delay.shortestFor
#check WilliamsSSE.Paper.Words.Delay.shortestFor_none
#check WilliamsSSE.Paper.Words.Delay.shortestFor_ok
#check WilliamsSSE.Paper.Words.Delay.earlier_than

-- Equation (20.7) | Stable recovery and a finite search interval at prescribed length
#check WilliamsSSE.Paper.Words.Delay.stationary
#check WilliamsSSE.Paper.Words.Delay.At.clears
#check WilliamsSSE.Paper.Words.Delay.At.recovers
#check WilliamsSSE.Paper.Words.Delay.At.inverse
#check WilliamsSSE.Paper.Words.Delay.At.evaluate
#check WilliamsSSE.Paper.Words.Delay.At.small
#check WilliamsSSE.Paper.Words.Delay.estimate
#check WilliamsSSE.Paper.Words.Delay.period
#check WilliamsSSE.Paper.Words.Delay.monotone
#check WilliamsSSE.Paper.Words.Delay.earlier_power
#check WilliamsSSE.Paper.Words.Delay.Early.bound
#check WilliamsSSE.Paper.Words.Delay.searchLimit
#check WilliamsSSE.Paper.Words.Delay.least_below
#check WilliamsSSE.Paper.Words.Delay.range_iff
#check WilliamsSSE.Paper.Pivot.sharp_minor
#check WilliamsSSE.Paper.Pivot.sharp_selected
#check WilliamsSSE.Paper.Words.Delay.byMinor_iff
#check WilliamsSSE.Paper.Words.Delay.byMinor_bits
#check WilliamsSSE.Paper.Fast.Witness.search_limit

-- Corollary 20.8 | Enumerating nonzero outer terms and the finite product set
#check WilliamsSSE.Paper.Words.Proper
#check WilliamsSSE.Paper.Words.outer
#check WilliamsSSE.Paper.Words.outer_sum
#check WilliamsSSE.Paper.Words.proper_iff
#check WilliamsSSE.Paper.Words.Proper.bounds
#check WilliamsSSE.Paper.Words.Proper.maximum
#check WilliamsSSE.Paper.Words.Closed.forward
#check WilliamsSSE.Paper.Words.Closed.reverse
#check WilliamsSSE.Paper.Words.boundary_returns
#check WilliamsSSE.Paper.Words.boundary_support
#check WilliamsSSE.Paper.Words.Products.trim
#check WilliamsSSE.Paper.Words.reducedAt
#check WilliamsSSE.Paper.Words.reduced_sound
#check WilliamsSSE.Paper.Words.reduced_complete
#check WilliamsSSE.Paper.Words.reduced_right
#check WilliamsSSE.Paper.Words.reduced_left
#check WilliamsSSE.Paper.Words.essentialPairs
#check WilliamsSSE.Paper.Words.essential_iff
#check WilliamsSSE.Paper.Words.essential_finite

-- Example 20.9 | A three-letter word with zero delay
#check WilliamsSSE.Paper.Words.Four.A₀
#check WilliamsSSE.Paper.Words.Four.B₀
#check WilliamsSSE.Paper.Words.Four.C₀
#check WilliamsSSE.Paper.Words.Four.R₀
#check WilliamsSSE.Paper.Words.Four.pow_A
#check WilliamsSSE.Paper.Words.Four.step
#check WilliamsSSE.Paper.Words.Four.word
#check WilliamsSSE.Paper.Words.Four.word_pair
#check WilliamsSSE.Paper.Words.Four.example_valid
#check WilliamsSSE.Paper.Words.Four.lower
#check WilliamsSSE.Paper.Words.Four.minimal_length
#check WilliamsSSE.Paper.Words.Four.shortest

-- Section 20.7, generator search | Completion by pairs of opposite signs
#check WilliamsSSE.Paper.Generators.covers_iff
#check WilliamsSSE.Paper.Generators.comparable
#check WilliamsSSE.Paper.Generators.smallest
#check WilliamsSSE.Paper.Generators.select
#check WilliamsSSE.Paper.Generators.pass
#check WilliamsSSE.Paper.Generators.once
#check WilliamsSSE.Paper.Generators.halt
#check WilliamsSSE.Paper.Generators.loop
#check WilliamsSSE.Paper.Generators.complete_eq
#check WilliamsSSE.Paper.Generators.Generates.close
#check WilliamsSSE.Paper.Generators.replace_two
#check WilliamsSSE.Paper.Generators.exact_sum
#check WilliamsSSE.Paper.Generators.Exact.between
#check WilliamsSSE.Paper.Generators.one_row
#check WilliamsSSE.Paper.Generators.Generates.thin
#check WilliamsSSE.Paper.Generators.generate
#check WilliamsSSE.Paper.Generators.minimal
#check WilliamsSSE.Paper.Generators.all_solutions
#check WilliamsSSE.Paper.Generators.independent

-- Theorem 21.1 | Deterministic polynomial space on explicit binary matrix pairs
#check WilliamsSSE.Paper.Machine.unrestricted
#check WilliamsSSE.Paper.Machine.explicit_test
#check WilliamsSSE.Paper.Machine.Binary.polynomial_space
#check WilliamsSSE.Paper.Machine.Bit.input_length
#check WilliamsSSE.Paper.Machine.Bit.sse_machine
#check WilliamsSSE.Paper.Machine.Bit.Explicit.sse
#check WilliamsSSE.Paper.Machine.Bit.Tapes.sse
#check WilliamsSSE.Paper.Machine.Bit.Tapes.Language.encoded
#check WilliamsSSE.Paper.Machine.Bit.Tapes.Language.both_languages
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

-- Running-time remark | Running time and Note 181, Problem 4.1
#check WilliamsSSE.Paper.Machine.Bit.config_time
#check WilliamsSSE.Paper.Space.running_time
#check WilliamsSSE.Paper.Space.polynomial_space_time
#check WilliamsSSE.Paper.Machine.Bit.Track.time
#check WilliamsSSE.Paper.Machine.Bit.Track.expTime
#check WilliamsSSE.Paper.Machine.Bit.Explicit.exponent
#check WilliamsSSE.Paper.Machine.Bit.Explicit.sse
#check WilliamsSSE.Paper.Machine.Bit.Tapes.sse
#check WilliamsSSE.Paper.Machine.Bit.Tapes.Path.configurations
#check WilliamsSSE.Paper.Machine.Bit.Tapes.Path.exponential
#check WilliamsSSE.Paper.Machine.Bit.Explicit.tape_timing
#check WilliamsSSE.Paper.Machine.Bit.Tapes.Language.encoded

-- Section 21.1 | Phase order before localization
#check WilliamsSSE.Paper.PhaseOrder.Difference.gcd
#check WilliamsSSE.Paper.PhaseOrder.padded
#check WilliamsSSE.Paper.PhaseOrder.route_iff
#check WilliamsSSE.Paper.PhaseOrder.phase_order
#check WilliamsSSE.Paper.PhaseOrder.small_return
#check WilliamsSSE.Paper.PhaseOrder.divides_all
#check WilliamsSSE.Paper.PhaseOrder.period_spec
#check WilliamsSSE.Paper.PhaseOrder.period_le
#check WilliamsSSE.Paper.PhaseOrder.bound
#check WilliamsSSE.Paper.PhaseOrder.short_test
#check WilliamsSSE.Paper.PhaseOrder.access_period
#check WilliamsSSE.Paper.PhaseOrder.access_gcd
#check WilliamsSSE.Paper.PhaseOrder.decision
#check WilliamsSSE.Paper.Clearing.Supports.principal
#check WilliamsSSE.Paper.StableOrder.integral_models
#check WilliamsSSE.Paper.StableOrder.reduce_basis
#check WilliamsSSE.Paper.StableOrder.image_table
#check WilliamsSSE.Paper.StableOrder.logicalBits_polynomial

-- Equation (21.1) | Testing one localized edge and its inverse
#check WilliamsSSE.Paper.Local.Arrow
#check WilliamsSSE.Paper.Local.Clears
#check WilliamsSSE.Paper.Local.Iso
#check WilliamsSSE.Paper.Local.Direct
#check WilliamsSSE.Paper.Local.test
#check WilliamsSSE.Paper.Local.test_iff
#check WilliamsSSE.Paper.Local.Direct.iso
#check WilliamsSSE.Paper.Local.reverse
#check WilliamsSSE.Paper.Local.directs_mem
#check WilliamsSSE.Paper.Local.links_mem
#check WilliamsSSE.Paper.Local.reversible
#check WilliamsSSE.Paper.Local.Clears.comp
#check WilliamsSSE.Paper.Local.Travel.iso

-- Section 21.2, size and paths | Uniform coordinate boxes and exact path products
#check WilliamsSSE.Paper.Local.first
#check WilliamsSSE.Paper.Local.room
#check WilliamsSSE.Paper.Local.span
#check WilliamsSSE.Paper.Local.envelope
#check WilliamsSSE.Paper.Local.width
#check WilliamsSSE.Paper.Local.total
#check WilliamsSSE.Paper.Local.adjacent
#check WilliamsSSE.Paper.Local.time_descent
#check WilliamsSSE.Paper.Local.scalar_descent
#check WilliamsSSE.Paper.Local.Control.change
#check WilliamsSSE.Paper.Local.Control.compare
#check WilliamsSSE.Paper.Local.localized
#check WilliamsSSE.Paper.Local.isomorphism
#check WilliamsSSE.Paper.Local.automorphisms
#check WilliamsSSE.Paper.Local.total_bits
#check WilliamsSSE.Paper.Local.totalBits_polynomial
#check WilliamsSSE.Paper.OrderLocalization.evaluation
#check WilliamsSSE.Paper.OrderLocalization.loops
#check WilliamsSSE.Paper.Corner.Layers.generate
#check WilliamsSSE.Paper.Corner.full_image
#check WilliamsSSE.Paper.Corner.ceiling
#check WilliamsSSE.Paper.Corner.cap
#check WilliamsSSE.Paper.Corner.Cover.power
#check WilliamsSSE.Paper.Corner.cap_le
#check WilliamsSSE.Paper.Corner.sample_bound
#check WilliamsSSE.Paper.Corner.cap_bits
#check WilliamsSSE.Paper.Corner.all_images

-- Section 21.3 | Clearing powers and lifting across a nilpotent ideal
#check WilliamsSSE.Paper.Corner.clears_by
#check WilliamsSSE.Paper.Corner.Reduction.lift_one
#check WilliamsSSE.Paper.Corner.correction
#check WilliamsSSE.Paper.Corner.correction_time
#check WilliamsSSE.Paper.Corner.Reduction.fixed_lift
#check WilliamsSSE.Paper.Corner.Reduction.lift
#check WilliamsSSE.Paper.Corner.kernel_sample
#check WilliamsSSE.Paper.Corner.Observation.time
#check WilliamsSSE.Paper.StableOrder.Projection.cleared
#check WilliamsSSE.Paper.StableOrder.clear_all
#check WilliamsSSE.Paper.Machine.Bit.sse_machine

-- Section 21.4 | Bit access to large integers, determinants and products
#check WilliamsSSE.Paper.Machine.Read
#check WilliamsSSE.Paper.Machine.column
#check WilliamsSSE.Paper.Machine.carry
#check WilliamsSSE.Paper.Machine.carry_bound
#check WilliamsSSE.Paper.Machine.next_carry
#check WilliamsSSE.Paper.Machine.sum_digit
#check WilliamsSSE.Paper.Machine.Stream.sum
#check WilliamsSSE.Paper.Machine.Read.complement
#check WilliamsSSE.Paper.Machine.Read.lt
#check WilliamsSSE.Paper.Machine.Read.sub
#check WilliamsSSE.Paper.Machine.Read.mul
#check WilliamsSSE.Paper.Space.Division.exact_product
#check WilliamsSSE.Paper.Space.Division.error
#check WilliamsSSE.Paper.Space.Division.near
#check WilliamsSSE.Paper.Space.Division.divide_eq
#check WilliamsSSE.Paper.Space.Division.degree
#check WilliamsSSE.Paper.Space.Division.width
#check WilliamsSSE.Paper.Machine.Read.trial
#check WilliamsSSE.Paper.Machine.Read.divide
#check WilliamsSSE.Paper.Machine.Read.mod
#check WilliamsSSE.Paper.Machine.Signed.mul
#check WilliamsSSE.Paper.Machine.Signed.div
#check WilliamsSSE.Paper.Machine.Stream.product
#check WilliamsSSE.Paper.Machine.Matrices.product
#check WilliamsSSE.Paper.IntegralDet.determinant_eq
#check WilliamsSSE.Paper.Machine.Entries.det
#check WilliamsSSE.Paper.Machine.Entries.adj

-- Section 21.4, graph search | Implicit graph, exact resources and path queries
#check WilliamsSSE.Paper.Address.addr_tuple
#check WilliamsSSE.Paper.Address.tuple_addr
#check WilliamsSSE.Paper.Address.code_matrix
#check WilliamsSSE.Paper.Address.matrix_code
#check WilliamsSSE.Paper.Address.graph_reduce
#check WilliamsSSE.Paper.Address.partial_sum
#check WilliamsSSE.Paper.Address.clock_size
#check WilliamsSSE.Paper.Address.congruence_size
#check WilliamsSSE.Paper.Address.recognizes
#check WilliamsSSE.Paper.Search.midpoint_iff
#check WilliamsSSE.Paper.Search.bounded_iff
#check WilliamsSSE.Paper.Search.reachable_iff
#check WilliamsSSE.Paper.Search.predecessor_iff
#check WilliamsSSE.Paper.Search.shortest_decrease
#check WilliamsSSE.Paper.Search.storage_injective
#check WilliamsSSE.Paper.Search.space
#check WilliamsSSE.Paper.Search.exact_resources
#check WilliamsSSE.Paper.Search.exponential
#check WilliamsSSE.Paper.Address.resources
#check WilliamsSSE.Paper.Machine.Edges.follow
#check WilliamsSSE.Paper.Machine.Edges.position
#check WilliamsSSE.Paper.Machine.GraphData.steps
#check WilliamsSSE.Paper.Machine.GraphData.numerators

-- Section 21.5 | Common-sign detection and the size of the comparison factor
#check WilliamsSSE.Paper.RatioSign.Balanced
#check WilliamsSSE.Paper.RatioSign.cancellation
#check WilliamsSSE.Paper.RatioSign.losses
#check WilliamsSSE.Paper.RatioSign.half
#check WilliamsSSE.Paper.RatioSign.geometric
#check WilliamsSSE.Paper.RatioSign.positive
#check WilliamsSSE.Paper.RatioSign.criterion
#check WilliamsSSE.Paper.RatioSign.overlap
#check WilliamsSSE.Paper.RatioSign.ratio
#check WilliamsSSE.Paper.RatioSign.row
#check WilliamsSSE.Paper.RatioSign.column
#check WilliamsSSE.Paper.RatioSign.balance
#check WilliamsSSE.Paper.RatioSign.delay
#check WilliamsSSE.Paper.Machine.signDelay
#check WilliamsSSE.Paper.Machine.signs_test

-- Section 21.6 | A triangular basis from independently selected minors
#check WilliamsSSE.Paper.Stairs.enlarged_iff
#check WilliamsSSE.Paper.Stairs.intermediate
#check WilliamsSSE.Paper.Minors.HasScalar
#check WilliamsSSE.Paper.Minors.scalar_minor
#check WilliamsSSE.Paper.Minors.prefix_data
#check WilliamsSSE.Paper.Minors.powers
#check WilliamsSSE.Paper.MinorWeights.exponent_eq
#check WilliamsSSE.Paper.MinorWeights.selected
#check WilliamsSSE.Paper.MinorWeights.double
#check WilliamsSSE.Paper.MinorWeights.precision
#check WilliamsSSE.Paper.MinorWeights.correct
#check WilliamsSSE.Paper.MinorWeights.sparse
#check WilliamsSSE.Paper.Minors.effect
#check WilliamsSSE.Paper.Minors.exact_division
#check WilliamsSSE.Paper.Minors.criterion
#check WilliamsSSE.Paper.Minors.on_diagonal
#check WilliamsSSE.Paper.Minors.determinant
#check WilliamsSSE.Paper.Minors.triangular_basis
#check WilliamsSSE.Paper.Minors.build
#check WilliamsSSE.Paper.Machine.Signed.newton
#check WilliamsSSE.Paper.Machine.Entries.gcd
#check WilliamsSSE.Paper.Machine.Entries.candidates
#check WilliamsSSE.Paper.Machine.Entries.triangular
#check WilliamsSSE.Paper.Machine.basis_value
#check WilliamsSSE.Paper.Minors.basis_index
#check WilliamsSSE.Paper.Minors.rows_gcd
#check WilliamsSSE.Paper.Minors.prefix_index

-- Section 21.7 | Reading the signed comparison and evaluating the periodic character
#check WilliamsSSE.Paper.Machine.ladder_frame
#check WilliamsSSE.Paper.Machine.ladder_word
#check WilliamsSSE.Paper.Machine.Entries.rectangles
#check WilliamsSSE.Paper.Counting.modulus
#check WilliamsSSE.Paper.Counting.width
#check WilliamsSSE.Paper.Counting.nonnegative
#check WilliamsSSE.Paper.Counting.evaluation
#check WilliamsSSE.Paper.Counting.counter_size
#check WilliamsSSE.Paper.Machine.Journey.pick_regular
#check WilliamsSSE.Paper.Machine.Journey.specified
#check WilliamsSSE.Paper.Machine.Journey.total_cost
#check WilliamsSSE.Paper.Machine.Journey.price
#check WilliamsSSE.Paper.Machine.group_test
#check WilliamsSSE.Paper.Machine.Journey.primitive
#check WilliamsSSE.Paper.Machine.Journey.prescribed
#check WilliamsSSE.Paper.Machine.recurrent_test
#check WilliamsSSE.Paper.Machine.unrestricted

-- Section 21.8, input | Field lengths, parsing and injectivity
#check WilliamsSSE.Paper.ShortLag.digits
#check WilliamsSSE.Paper.ShortLag.size
#check WilliamsSSE.Paper.Machine.Binary.push
#check WilliamsSSE.Paper.Machine.Binary.head_push
#check WilliamsSSE.Paper.Machine.Binary.tail_push
#check WilliamsSSE.Paper.Machine.Binary.push_bounds
#check WilliamsSSE.Paper.Machine.Binary.stream
#check WilliamsSSE.Paper.Machine.Binary.stream_length
#check WilliamsSSE.Paper.Machine.Binary.encode
#check WilliamsSSE.Paper.Machine.Binary.write
#check WilliamsSSE.Paper.Machine.Binary.write_injective
#check WilliamsSSE.Paper.Machine.Binary.size
#check WilliamsSSE.Paper.Machine.Binary.code
#check WilliamsSSE.Paper.Machine.Binary.bounds
#check WilliamsSSE.Paper.Machine.Binary.injective
#check WilliamsSSE.Paper.Machine.Binary.input
#check WilliamsSSE.Paper.Machine.Binary.data
#check WilliamsSSE.Paper.Machine.Bit.input_length
#check WilliamsSSE.Paper.Machine.Bit.Tapes.stream_word
#check WilliamsSSE.Paper.Machine.Bit.Tapes.stream_injective

-- Section 21.8, program and witnesses | Fixed program, bounded terms and checking candidate strings
#check WilliamsSSE.Paper.Machine.Term
#check WilliamsSSE.Paper.Machine.Op.apply
#check WilliamsSSE.Paper.Machine.Run
#check WilliamsSSE.Paper.Machine.Term.eval
#check WilliamsSSE.Paper.Machine.Term.clipped
#check WilliamsSSE.Paper.Machine.Term.clipped_le
#check WilliamsSSE.Paper.Machine.Run.agrees
#check WilliamsSSE.Paper.Comparisons.card_states
#check WilliamsSSE.Paper.Comparison.reorder
#check WilliamsSSE.Paper.Comparison.commute
#check WilliamsSSE.Paper.Comparison.determined
#check WilliamsSSE.Paper.Comparison.range_size
#check WilliamsSSE.Paper.Comparison.selection
#check WilliamsSSE.Paper.Comparison.collect
#check WilliamsSSE.Paper.Comparison.compress
#check WilliamsSSE.Paper.Machine.bothWays
#check WilliamsSSE.Paper.Machine.deliver
#check WilliamsSSE.Paper.Machine.starts
#check WilliamsSSE.Paper.Machine.discharge
#check WilliamsSSE.Paper.Machine.recurrent_test

-- Section 21.8, interpreter | Simulation of bounded recursion with binary stacks
#check WilliamsSSE.Paper.Machine.Bit.cost
#check WilliamsSSE.Paper.Machine.Bit.execution
#check WilliamsSSE.Paper.Machine.Bit.closed
#check WilliamsSSE.Paper.Machine.Bit.live_bounds
#check WilliamsSSE.Paper.Machine.Bit.interpreter
#check WilliamsSSE.Paper.Machine.Bit.min_times
#check WilliamsSSE.Paper.Machine.Bit.Work.copy
#check WilliamsSSE.Paper.Machine.Bit.Work.inc
#check WilliamsSSE.Paper.Machine.Bit.Work.dec
#check WilliamsSSE.Paper.Machine.Bit.Easy.fold
#check WilliamsSSE.Paper.Machine.Bit.Easy.mul
#check WilliamsSSE.Paper.Machine.Bit.Easy.power
#check WilliamsSSE.Paper.Machine.Bit.Easy.div
#check WilliamsSSE.Paper.Machine.Bit.Easy.sqrt
#check WilliamsSSE.Paper.Machine.Bit.Easy.pair
#check WilliamsSSE.Paper.Machine.Bit.Easy.left
#check WilliamsSSE.Paper.Machine.Bit.Easy.right
#check WilliamsSSE.Paper.Machine.Bit.Easy.head
#check WilliamsSSE.Paper.Machine.Bit.Easy.tail
#check WilliamsSSE.Paper.Machine.Bit.Easy.push
#check WilliamsSSE.Paper.Machine.Bit.implement
#check WilliamsSSE.Paper.Machine.Bit.Exec.simulate
#check WilliamsSSE.Paper.Machine.Bit.Work.compute
#check WilliamsSSE.Paper.Machine.Bit.Track.time

-- Section 21.8, all inputs | A strict all-length numerical time bound
#check WilliamsSSE.Paper.Machine.Bit.Explicit.exponent
#check WilliamsSSE.Paper.Machine.Bit.Explicit.polynomial
#check WilliamsSSE.Paper.Machine.Bit.Explicit.threshold
#check WilliamsSSE.Paper.Machine.Bit.Explicit.geometric
#check WilliamsSSE.Paper.Machine.Bit.Explicit.majorant
#check WilliamsSSE.Paper.Machine.Bit.Explicit.lower
#check WilliamsSSE.Paper.Machine.Bit.Explicit.Read.bounds
#check WilliamsSSE.Paper.Machine.Bit.Explicit.Read.size
#check WilliamsSSE.Paper.Machine.Bit.Explicit.restore_path
#check WilliamsSSE.Paper.Machine.Bit.Explicit.table
#check WilliamsSSE.Paper.Machine.Bit.Explicit.cached
#check WilliamsSSE.Paper.Machine.Bit.Explicit.scan_budget
#check WilliamsSSE.Paper.Machine.Bit.Explicit.started
#check WilliamsSSE.Paper.Machine.Bit.Explicit.full_budget
#check WilliamsSSE.Paper.Machine.Bit.Explicit.prepare
#check WilliamsSSE.Paper.Machine.Bit.Explicit.timing
#check WilliamsSSE.Paper.Machine.Bit.Explicit.sse
#check WilliamsSSE.Paper.Machine.Bit.Explicit.exponent_linear
#check WilliamsSSE.Paper.Machine.Bit.Explicit.short_tape
#check WilliamsSSE.Paper.Machine.Bit.Explicit.long_tape
#check WilliamsSSE.Paper.Machine.Bit.Explicit.tape_timing
#check WilliamsSSE.Paper.Machine.Bit.Tapes.Language.encoded

-- Section 21.8, local machine | Local four-symbol work tapes
#check WilliamsSSE.Paper.Machine.Bit.Tapes.Program
#check WilliamsSSE.Paper.Machine.Bit.Tapes.Program.step
#check WilliamsSSE.Paper.Machine.Bit.Tapes.Path
#check WilliamsSSE.Paper.Machine.Bit.Tapes.enc_clear
#check WilliamsSSE.Paper.Machine.Bit.Tapes.enc_pop
#check WilliamsSSE.Paper.Machine.Bit.Tapes.pos_le
#check WilliamsSSE.Paper.Machine.Bit.Tapes.test_tag
#check WilliamsSSE.Paper.Machine.Bit.Tapes.pop_works
#check WilliamsSSE.Paper.Machine.Bit.Tapes.push_works
#check WilliamsSSE.Paper.Machine.Bit.Tapes.compile
#check WilliamsSSE.Paper.Machine.Bit.Tapes.advance_all
#check WilliamsSSE.Paper.Machine.Bit.Tapes.copy_stream
#check WilliamsSSE.Paper.Machine.Bit.Tapes.simulation
#check WilliamsSSE.Paper.Machine.Bit.Tapes.overhead
#check WilliamsSSE.Paper.Machine.Bit.Tapes.sse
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

-- Section 21.8, arbitrary binary inputs | Total decision on arbitrary binary strings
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
#check WilliamsSSE.Paper.Machine.Bit.Tapes.Language.encoded
#check WilliamsSSE.Paper.Machine.Bit.Tapes.Language.Dynamical
#check WilliamsSSE.Paper.Machine.Bit.Tapes.Language.dynamical_iff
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

-- Theorem 21.2 | One exponential bound for both kinds of lag witness
#check WilliamsSSE.Paper.ShortLag.digits
#check WilliamsSSE.Paper.ShortLag.size
#check WilliamsSSE.Paper.ShortLag.Witness
#check WilliamsSSE.Paper.ShortLag.trim
#check WilliamsSSE.Paper.ShortLag.certificates
#check WilliamsSSE.Paper.ShortLag.recurrent
#check WilliamsSSE.Paper.ShortLag.Core.bound
#check WilliamsSSE.Paper.ShortLag.Both
#check WilliamsSSE.Paper.ShortLag.shorten
#check WilliamsSSE.Paper.ShortLag.uniform
#check WilliamsSSE.Paper.ShortLag.bits
#check WilliamsSSE.Paper.ShortLag.bits_polynomial
#check WilliamsSSE.Paper.ShortLag.polynomial_cost
#check WilliamsSSE.Paper.ShortLag.short_lag
#check WilliamsSSE.Paper.ShortLag.limitAt
#check WilliamsSSE.Paper.ShortLag.shift
#check WilliamsSSE.Paper.ShortLag.strong
#check WilliamsSSE.Paper.ShortLag.single
#check WilliamsSSE.Paper.Machine.Bit.input_length

-- Section 21.9, the order | Stable projection, order and quotient sizes
#check WilliamsSSE.Paper.ShortLag.saturation
#check WilliamsSSE.Paper.ShortLag.matching
#check WilliamsSSE.Paper.StableOrder.projection
#check WilliamsSSE.Paper.StableOrder.Projection.central
#check WilliamsSSE.Paper.StableOrder.Projection.fixed
#check WilliamsSSE.Paper.StableOrder.adjoin
#check WilliamsSSE.Paper.StableOrder.Projection.cleared
#check WilliamsSSE.Paper.StableOrder.Projection.clock_power
#check WilliamsSSE.Paper.Pivot.sharp_minor
#check WilliamsSSE.Paper.Pivot.small_inverse
#check WilliamsSSE.Paper.StableOrder.Projection.step_inverse
#check WilliamsSSE.Paper.StableOrder.Projection.integral_inverse
#check WilliamsSSE.Paper.StableOrder.Projection.denominator
#check WilliamsSSE.Paper.Elimination.kernel
#check WilliamsSSE.Paper.Elimination.solve
#check WilliamsSSE.Paper.StableOrder.sized_basis
#check WilliamsSSE.Paper.StableOrder.trace_bound
#check WilliamsSSE.Paper.StableOrder.reduce_basis
#check WilliamsSSE.Paper.StableOrder.project_clock
#check WilliamsSSE.Paper.StableOrder.project_data
#check WilliamsSSE.Paper.StableOrder.Projection.polynomial
#check WilliamsSSE.Paper.StableOrder.Projection.polynomial_inverse
#check WilliamsSSE.Paper.StableOrder.RangeAt.inverse_right
#check WilliamsSSE.Paper.StableOrder.Projection.power_formulas

-- Lemma 21.3 | Uniform positivity after a bounded delay
#check WilliamsSSE.Paper.PhaseColor.Character.mul
#check WilliamsSSE.Paper.PhaseColor.Character.nil
#check WilliamsSSE.Paper.PhaseColor.Character.descend
#check WilliamsSSE.Paper.PhaseColor.Source.character
#check WilliamsSSE.Paper.PhaseColor.Source.detects
#check WilliamsSSE.Paper.PhaseColor.Detects.complete
#check WilliamsSSE.Paper.PhaseColor.by_reference
#check WilliamsSSE.Paper.Corner.Observation.delay
#check WilliamsSSE.Paper.Corner.Observation.piece
#check WilliamsSSE.Paper.Corner.Observation.compose
#check WilliamsSSE.Paper.Corner.Rounded.delay
#check WilliamsSSE.Paper.Rounding.convex
#check WilliamsSSE.Paper.Orbit.stop
#check WilliamsSSE.Paper.Orbit.stop_bits
#check WilliamsSSE.Paper.Corner.Observation.real_combinations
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

-- Lemma 21.4 | Preserving a point while factoring a signed map
#check WilliamsSSE.Paper.Frames.project_kernel
#check WilliamsSSE.Paper.Frames.solutions
#check WilliamsSSE.Paper.Frames.Through.positive
#check WilliamsSSE.Paper.Corner.positive_pieces
#check WilliamsSSE.Paper.Corner.lift_pieces
#check WilliamsSSE.Paper.Corner.path_lift
#check WilliamsSSE.Paper.Corner.gap_eq
#check WilliamsSSE.Paper.Corner.fixing
#check WilliamsSSE.Paper.Corner.fixing_power
#check WilliamsSSE.Paper.Corner.adjust_point
#check WilliamsSSE.Paper.Corner.twist_residual
#check WilliamsSSE.Paper.Corner.inverse_tail
#check WilliamsSSE.Paper.Corner.Rounded.tail_bound
#check WilliamsSSE.Paper.Corner.close_at
#check WilliamsSSE.Paper.Corner.precision_bits
#check WilliamsSSE.Paper.Corner.Mixture
#check WilliamsSSE.Paper.Corner.Blend.finite
#check WilliamsSSE.Paper.Corner.close_integral
#check WilliamsSSE.Paper.Corner.integral_fix
#check WilliamsSSE.Paper.Corner.Box.atom
#check WilliamsSSE.Paper.Corner.atom_bits
#check WilliamsSSE.Paper.Corner.Rounded.atoms
#check WilliamsSSE.Paper.Corner.small_factors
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

-- Section 21.9, finite action | Finite actions preserving realizability up to delay
#check WilliamsSSE.Linear.state
#check WilliamsSSE.Linear.compare
#check WilliamsSSE.Linear.image
#check WilliamsSSE.Linear.image_delay
#check WilliamsSSE.Linear.inject_profiles
#check WilliamsSSE.Paper.Comparisons.card_states
#check WilliamsSSE.Paper.Comparisons.stateBits_polynomial
#check WilliamsSSE.Paper.Corner.continuation
#check WilliamsSSE.Paper.Corner.with_sign
#check WilliamsSSE.Paper.Corner.preserve_state
#check WilliamsSSE.Paper.Corner.bounded_state
#check WilliamsSSE.Paper.Corner.witness_state
#check WilliamsSSE.Paper.Corner.small_delay
#check WilliamsSSE.Paper.Corner.short_at
#check WilliamsSSE.Paper.Corner.lag_at
#check WilliamsSSE.Paper.Corner.short_lag
#check WilliamsSSE.Paper.StableOrder.choose_comparison
#check WilliamsSSE.Paper.ShortLag.outward
#check WilliamsSSE.Paper.ShortLag.home
#check WilliamsSSE.Paper.ShortLag.shorten
#check WilliamsSSE.Paper.Corner.Loop

-- Section 21.9, a monomial bound | The explicit degree and coefficient in the lag bound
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
#check WilliamsSSE.Paper.ShortLag.Numerics.Entry.Bounds
#check WilliamsSSE.Paper.ShortLag.Numerics.Entry.number
#check WilliamsSSE.Paper.ShortLag.Numerics.Entry.sum
#check WilliamsSSE.Paper.ShortLag.Numerics.Entry.product
#check WilliamsSSE.Paper.ShortLag.Numerics.Entry.raise
#check WilliamsSSE.Paper.ShortLag.Numerics.checkx

-- Section 21.9, order | Order, basis and projection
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

-- Section 21.9, quotient | Trace forms and quotient coordinates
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

-- Section 21.9, lattice | Bounds in the integral graph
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

-- Section 21.9, frames | Lifts, path data and approximation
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

-- Section 21.9, parameters | Dependence on the remaining input width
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

-- Section 21.9, wait | Application to the two delay estimates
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

-- Section 21.9, total | The final sum and exponent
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
#check WilliamsSSE.Paper.ShortLag.Numerics.rowE_value
#check WilliamsSSE.Paper.ShortLag.Numerics.covers
#check WilliamsSSE.Paper.ShortLag.Numerics.rowJ_value

-- Section 21.9, bounded searches | Concrete lag exponent and three bounded searches
#check WilliamsSSE.Paper.ShortLag.trimBits
#check WilliamsSSE.Paper.ShortLag.periodBits
#check WilliamsSSE.Paper.ShortLag.period_size
#check WilliamsSSE.Paper.ShortLag.liveBits
#check WilliamsSSE.Paper.ShortLag.bits
#check WilliamsSSE.Paper.ShortLag.polynomial
#check WilliamsSSE.Paper.ShortLag.explicit
#check WilliamsSSE.Paper.ShortLag.bound
#check Williams.LagSearch.inflate
#check Williams.LagSearch.rect_bound
#check Williams.LagSearch.normal_pair
#check Williams.LagSearch.forward
#check Williams.LagSearch.shift_decision
#check Williams.LagSearch.strong_decision
#check Williams.LagSearch.finite_integral_search
#check WilliamsSSE.Paper.ShortLag.shift
#check WilliamsSSE.Paper.ShortLag.strong
#check WilliamsSSE.Paper.ShortLag.single

-- Equation (22.1) | Bounded words and the unbounded SSE relation
#check SSEID.level
#check SSEID.Params.d
#check SSEID.Params.steps
#check SSEID.Params.h
#check SSEID.Params.b
#check SSEID.Protocol.format
#check SSEID.Chain
#check SSEID.Protocol.statement
#check SSEID.Chain.sse
#check SSEID.Circuit.Privacy.statement_sse
#check SSEID.Circuit.Encoding.bits
#check SSEID.Circuit.Encoding.decodeWord
#check SSEID.Circuit.Encoding.bounded
#check SSEID.Circuit.Encoding.validBits
#check SSEID.Circuit.OneProtocol.Checked
#check SSEID.Circuit.OneProtocol.matrix_word
#check SSEID.Circuit.OneProtocol.decoded_injective

-- Section 22.1, exact certificates | Exact agreement of the bounded relation with certificate checking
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

-- Equation (22.2) | The exact distributional hypothesis
#check SSEID.Circuit.validWidth
#check SSEID.Circuit.issued
#check SSEID.Circuit.HardSSE
#check SSEID.Circuit.Gets
#check SSEID.Circuit.Builds
#check SSEID.Circuit.Fair
#check SSEID.Circuit.ActiveCost
#check SSEID.Circuit.LearningCost
#check SSEID.Rates.Small
#check SSEID.Rates.negligible_iff
#check SSEID.Circuit.Encoding.issuedBits
#check SSEID.Circuit.Encoding.BitHypothesis
#check SSEID.Circuit.Encoding.issued_bits
#check SSEID.Circuit.Encoding.bit_iff
#check SSEID.Circuit.normalize_ok
#check SSEID.Circuit.HardSSE.answers
#check SSEID.Circuit.OneProtocol.checkProbability
#check SSEID.Circuit.OneProtocol.same_probability
#check SSEID.Circuit.OneProtocol.Premise
#check SSEID.Circuit.OneProtocol.premise_iff

-- Theorem 22.1 | Identification after sequential learning
#check SSEID.Circuit.Identification
#check SSEID.Circuit.identification
#check SSEID.Circuit.from_generator
#check SSEID.Circuit.sequential_privacy
#check SSEID.Circuit.active_security
#check SSEID.Protocol.Prover.extraction_gap
#check SSEID.Protocol.knowledgeError_lt
#check SSEID.Protocol.Wire.perfect
#check SSEID.Params.challenge_error
#check SSEID.Circuit.Encoding.Result
#check SSEID.Circuit.Encoding.result
#check SSEID.Circuit.Privacy.AuxiliaryPrivacy
#check SSEID.Circuit.Privacy.identification_auxiliary
#check SSEID.Circuit.Messages.sequential
#check SSEID.Circuit.Messages.identification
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
#check SSEID.Circuit.OneProtocol.FullPrivacy
#check SSEID.Circuit.OneProtocol.Active
#check SSEID.Circuit.OneProtocol.full_privacy
#check SSEID.Circuit.OneProtocol.Guarantees
#check SSEID.Circuit.OneProtocol.identification
#check SSEID.Circuit.OneProtocol.checked_identification

-- Lemma 22.2 | Enrollment on every seed
#check SSEID.Codec.seed
#check SSEID.Enrollment.Seed
#check SSEID.Enrollment.initial
#check SSEID.Enrollment.State.pick
#check SSEID.Enrollment.walk
#check SSEID.Enrollment.leftRun
#check SSEID.Enrollment.rightRun
#check SSEID.Enrollment.word
#check SSEID.Enrollment.word_length
#check SSEID.Enrollment.Path.back
#check SSEID.Enrollment.Path.append
#check SSEID.Enrollment.Path.chain
#check SSEID.Codec.fromCoins_correct
#check SSEID.Protocol.key_statement
#check SSEID.Enrollment.keygen_sse
#check SSEID.Circuit.enrollment
#check SSEID.Circuit.Encoding.uniform_seed
#check SSEID.Circuit.Encoding.independent
#check SSEID.Circuit.Encoding.independent_fields
#check SSEID.Circuit.Encoding.correct
#check SSEID.Circuit.Encoding.key_size
#check SSEID.Circuit.Encoding.Issued
#check SSEID.Circuit.Encoding.issued_seed
#check SSEID.Circuit.Encoding.enrollment_all

-- Equation (22.3) | Choice count, positivity and bit bounds
#check SSEID.Enrollment.State.lower
#check SSEID.Enrollment.State.menu_size
#check SSEID.Enrollment.State.pick_spec
#check SSEID.Enrollment.State.pick_surjective
#check SSEID.Enrollment.State.dot_update
#check SSEID.Enrollment.State.factor_step
#check SSEID.Enrollment.Bounded
#check SSEID.Enrollment.vecLimit
#check SSEID.Enrollment.errLimit
#check SSEID.Enrollment.initial_bounded
#check SSEID.Enrollment.initial_odd
#check SSEID.Enrollment.Bounded.update
#check SSEID.Enrollment.Bounded.mat
#check SSEID.Enrollment.Bounded.factors
#check SSEID.Params.entry_capacity
#check SSEID.Enrollment.walk_correct
#check SSEID.Circuit.Gets.remainder
#check SSEID.Circuit.Gets.selectMove

-- Lemma 22.3 | A one-bit generator under the one-way hypothesis
#check SSEID.Circuit.OneWay
#check SSEID.Circuit.Secure
#check SSEID.Circuit.OneSize
#check SSEID.Hill.one_bit
#check SSEID.Circuit.oneBitTheorem
#check SSEID.Endpoint.output_law
#check SSEID.Endpoint.inversion_bound
#check SSEID.Endpoint.inversion_negligible
#check SSEID.Circuit.padded_size
#check SSEID.Circuit.HardSSE.oneWay

-- Equation (22.4) | One conditional bit
#check SSEID.Hill.eligible
#check SSEID.Hill.eligible_gap
#check SSEID.Hill.two_rows
#check SSEID.Hill.sample_square
#check SSEID.Hill.sample_bound
#check SSEID.Hill.goldreich_levin
#check SSEID.Hill.score_rate
#check SSEID.Hill.fibre_loss
#check SSEID.Hill.conditional_bit
#check SSEID.Hill.compute_reduced

-- Equation (22.5) | Compression, block widths and total loss
#check SSEID.Hill.leftover
#check SSEID.Hill.weight_lower
#check SSEID.Hill.width
#check SSEID.Hill.expected_total
#check SSEID.Hill.payload_lower
#check SSEID.Hill.product_tail
#check SSEID.Hill.tail
#check SSEID.Hill.generate
#check SSEID.Hill.first_gap
#check SSEID.Hill.later_gap
#check SSEID.Hill.loss
#check SSEID.Hill.block_security
#check SSEID.Hill.poly_reduction
#check SSEID.Hill.tunable
#check SSEID.Hill.secure_blocks

-- Section 22.3, lengths | From block lengths to all parameters and full pads
#check SSEID.Hill.budgetLen
#check SSEID.Hill.stretch
#check SSEID.Hill.sized
#check SSEID.Hill.index
#check SSEID.Hill.member
#check SSEID.Hill.proj_uniform
#check SSEID.Hill.extend
#check SSEID.Hill.at_length
#check SSEID.Hill.family_size
#check SSEID.Hill.family_secure
#check SSEID.Stretch.generator
#check SSEID.Stretch.pad_gap
#check SSEID.Circuit.OneSize.stretch

-- Equation (22.6) | The ordered residual system
#check SSEID.Params.w
#check SSEID.Params.n
#check SSEID.Params.q
#check SSEID.Codec.side_order
#check SSEID.Codec.index
#check SSEID.Codec.gates
#check SSEID.decode
#check SSEID.entry
#check SSEID.residual
#check SSEID.Protocol.F
#check SSEID.residual_quad
#check SSEID.Protocol.quadratic
#check SSEID.Circuit.Gets.quadratic

-- Lemma 22.4 | Zeros and the three local equations
#check SSEID.is_bit
#check SSEID.decode_bound
#check SSEID.dot_bound
#check SSEID.exact_eq
#check SSEID.Params.capacity
#check SSEID.residual_iff
#check SSEID.Protocol.zeros
#check SSEID.Protocol.encode
#check SSEID.Protocol.read_encode
#check SSEID.Protocol.zeroEquiv
#check SSEID.ans
#check SSEID.three_add
#check SSEID.Protocol.localY
#check SSEID.Protocol.message_sum

-- Lemma 22.5 | One verifier string for the session
#check SSEID.Codec.view
#check SSEID.Binding.tap
#check SSEID.Binding.toe
#check SSEID.Binding.toe_uniform
#check SSEID.Binding.commit
#check SSEID.Binding.bad_card
#check SSEID.Binding.bad_probability
#check SSEID.Binding.hiding_gap
#check SSEID.Protocol.commitment
#check SSEID.Protocol.session_binding
#check SSEID.Protocol.view_unique
#check SSEID.Protocol.frame_gap

-- Section 22.6 | Exchange, acceptance and perfect completeness
#check SSEID.Protocol.openings
#check SSEID.Protocol.message
#check SSEID.Protocol.position
#check SSEID.Protocol.checks
#check SSEID.Protocol.completeness_word
#check SSEID.Protocol.Wire.exchange
#check SSEID.Protocol.Wire.verifies_exchange
#check SSEID.Protocol.Wire.participant
#check SSEID.Protocol.Wire.perfect
#check SSEID.Protocol.Plan
#check SSEID.Protocol.Node
#check SSEID.Protocol.Node.label
#check SSEID.Protocol.Prover
#check SSEID.Circuit.Encoding.channel
#check SSEID.Circuit.Encoding.accepts
#check SSEID.Circuit.Encoding.completeness
#check SSEID.Circuit.Encoding.enrollment_complete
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

-- Lemma 22.6 | Distribution of the visible data
#check SSEID.Protocol.rotate
#check SSEID.rotatePair
#check SSEID.Protocol.honest_rotate
#check SSEID.Protocol.replaceMask
#check SSEID.Protocol.pair_identity
#check SSEID.Protocol.observed
#check SSEID.Protocol.erase_local
#check SSEID.Protocol.erase_simulated
#check SSEID.Protocol.exact_marginal

-- Equation (22.10) | Sequential simulation with a fixed trial cap
#check SSEID.Protocol.Node.cap_gap
#check SSEID.Protocol.Plan.epsilon
#check SSEID.Protocol.Plan.simulation_gap
#check SSEID.Protocol.Plan.learn_law
#check SSEID.Protocol.Plan.interact_law
#check SSEID.Protocol.Learning.diff_law
#check SSEID.Protocol.Learning.bound
#check SSEID.Protocol.learning_reduction
#check SSEID.Circuit.simulator
#check SSEID.Circuit.simulator_size
#check SSEID.Circuit.LearningCost.testable
#check SSEID.Circuit.sequential_privacy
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

-- Equation (22.11) | Extraction from the four challenge responses
#check SSEID.Protocol.three_checks
#check SSEID.pass_bound
#check SSEID.survivor_bound
#check SSEID.Protocol.Prover.candidate_valid
#check SSEID.Protocol.Prover.uncovered
#check SSEID.Protocol.Prover.extraction_gap
#check SSEID.Protocol.Prover.extractWord
#check SSEID.Protocol.Prover.finite_extraction
#check SSEID.Circuit.ReadsProver.extractFinal
#check SSEID.Circuit.OneProtocol.Certified
#check SSEID.Circuit.OneProtocol.certified_iff
#check SSEID.Circuit.OneProtocol.certificate_gap

-- Equation (22.12) | Active experiment and loss
#check SSEID.Protocol.activeError
#check SSEID.Protocol.Adversary.per_key
#check SSEID.Protocol.Adversary.active_bound
#check SSEID.Protocol.Adversary.wordProcedure
#check SSEID.Protocol.Adversary.public_bound
#check SSEID.Protocol.Attempt.bound
#check SSEID.Protocol.active_reduction
#check SSEID.Circuit.HardSSE.word
#check SSEID.Rates.active
#check SSEID.Circuit.active_security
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

-- Equation (22.13) | Exact length and power bounds
#check SSEID.Params.endpointBits
#check SSEID.Params.proverCoins
#check SSEID.Params.sessionBits
#check SSEID.Params.dim_pow
#check SSEID.Params.width_bounds
#check SSEID.Params.word_bounds
#check SSEID.Params.output_bound
#check SSEID.Params.view_bounds
#check SSEID.Params.communication_bounds
#check SSEID.Params.sample_sizes
#check SSEID.Protocol.Wire.coins
#check SSEID.Protocol.Wire.coins_uniform
#check SSEID.Protocol.Wire.bits
#check SSEID.Protocol.Wire.transcript
#check SSEID.Circuit.Encoding.randomBits
#check SSEID.Circuit.Encoding.uniform_draw

-- Section 22.11, circuit costs | Circuit costs for the parties and reductions
#check SSEID.Circuit.Run
#check SSEID.Circuit.Builds
#check SSEID.Circuit.Easy
#check SSEID.Circuit.Gets.unroll
#check SSEID.Circuit.Easy.unroll
#check SSEID.Circuit.enrollment
#check SSEID.Circuit.Session.exchange
#check SSEID.Circuit.Session.honestTranscript
#check SSEID.Circuit.checkTranscript
#check SSEID.Circuit.ReadsPlan.learn
#check SSEID.Circuit.ReadsPlan.interact
#check SSEID.Circuit.ReadsPlan.atSlot
#check SSEID.Circuit.ReadsProver.verifyFinal
#check SSEID.Circuit.ReadsProver.extractFinal
#check SSEID.Circuit.LearningCost.cost
#check SSEID.Circuit.ActiveCost
#check SSEID.Circuit.Encoding.packet_layout
#check SSEID.Circuit.Encoding.read_packet
#check SSEID.Circuit.Encoding.decode_size
#check SSEID.Circuit.Encoding.encode_size
#check SSEID.Circuit.Encoding.exchange_size
#check SSEID.Circuit.Encoding.verifier_size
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
#check SSEID.Circuit.History.fair_narrow
#check SSEID.Circuit.History.state_narrow
#check SSEID.Circuit.History.push_gates
#check SSEID.Circuit.History.receive_gates
#check SSEID.Circuit.History.recorded_node
#check SSEID.Circuit.History.recorded_plan
#check SSEID.Circuit.History.withHistory
#check SSEID.Circuit.History.viewPorts
#check SSEID.Circuit.History.cost

-- Section 22.11, main statements | The four principal conclusions in a single theorem
#check WilliamsSSE.Paper.main_results
#check WilliamsSSE.strongShiftEquivalence_decidable
#check WilliamsSSE.Paper.Machine.Bit.Tapes.Language.encoded
#check WilliamsSSE.Paper.ShortLag.binary_lag
#check SSEID.Circuit.Encoding.result

-- Additional declarations for numbered equations
-- Equation (2.2)
#check WilliamsSSE.Paper.Stationary.Entry.eq_iff
#check WilliamsSSE.Paper.Stationary.duality
#check WilliamsSSE.Paper.Stationary.dual_composition

-- Equation (2.6)
#check WilliamsSSE.Paper.Cuts.cut
#check WilliamsSSE.Paper.Cuts.blocks
#check WilliamsSSE.Paper.Cuts.cut_finite

-- Equation (3.6)
#check WilliamsSSE.Bridge.Lifts

-- Equation (3.7)
#check Williams.Congruence.Character.comparison
#check Williams.Congruence.Character.omega

-- Equation (3.8)
#check Williams.Congruence.Slots.Pairing.four_display
#check Williams.Congruence.Slots.inverse_laws

-- Equation (4.1)
#check Williams.Restriction.hit
#check Williams.Restriction.Roots.top
#check Williams.Restriction.Roots.sweep

-- Equation (4.2)
#check WilliamsSSE.Paper.Locality.delta_read
#check WilliamsSSE.Paper.Forward.delta
#check WilliamsSSE.Paper.Forward.omegaClass
#check WilliamsSSE.Paper.Forward.quotient

-- Equation (5.1)
#check WilliamsSSE.Duration.Sheet.schur
#check WilliamsSSE.Duration.cut_eq

-- Equation (6.1)
#check WilliamsSSE.Paper.Normalization.Side.split
#check WilliamsSSE.Duration.split_schur

-- Equation (6.3)
#check WilliamsSSE.Estimate.Pricing
#check WilliamsSSE.Estimate.high_form
#check WilliamsSSE.Estimate.Pricing.profile

-- Equation (7.1)
#check WilliamsSSE.Bridge.Protected.ready
#check WilliamsSSE.Bridge.Ready
#check WilliamsSSE.Bridge.Lifts.matched
#check WilliamsSSE.Bridge.Matched

-- Equation (8.1)
#check WilliamsSSE.Paper.Interpolation.tail
#check WilliamsSSE.Paper.Interpolation.limit

-- Equation (8.2)
#check Williams.Crossing.fixCost
#check Williams.Crossing.adjust
#check Williams.Crossing.adjust_diff
#check Williams.Crossing.fixed_det

-- Equation (8.3)
#check Williams.Crossing.remDet_product
#check Williams.Crossing.cost_endpoint
#check Williams.Crossing.cost_path
#check Williams.Crossing.exact_cost

-- Equation (8.4)
#check Williams.Crossing.killed_inverse
#check Williams.Crossing.OnePole.formula
#check Williams.Crossing.OnePole.back

-- Equation (8.5)
#check Williams.Transport.Lift.col
#check Williams.Transport.Lift.row

-- Equation (9.1)
#check Williams.Rounding.Slack
#check Williams.Rounding.continuous_tracking
#check Williams.Rounding.integral_tracking

-- Equation (9.2)
#check Williams.Rounding.two
#check Williams.Rounding.four
#check Williams.Rounding.two_word

-- Equation (9.3)
#check Williams.Rounding.eight
#check Williams.Rounding.ByParts.four

-- Equation (10.2)
#check Williams.Rounding.room
#check Williams.Rounding.Tuning.reach
#check Williams.Crossing.Window.reach
#check Williams.Crossing.Window.calibrated

-- Equation (10.3)
#check Williams.Rounding.copy
#check Williams.Rounding.copy_return
#check Williams.Rounding.Safe.doubled

-- Equation (10.4)
#check Williams.Rounding.Hub.in_return
#check Williams.Rounding.Hub.out_return
#check Williams.Rounding.Hub.FiniteData.finite_cut

-- Equation (10.5)
#check Williams.Crossing.Window.margins

-- Equation (11.1)
#check Williams.Components.delete_one

-- Equation (11.2)
#check Williams.Components.Lag
#check Williams.PositiveDelay.lag_iff

-- Equation (11.3)
#check Williams.Components.Cut.cut_eq
#check Williams.Components.Cut.cut_through

-- Equation (11.4)
#check Williams.Components.word_diagonal
#check Williams.Components.reverse_word
#check Williams.Action.Word.comm

-- Equation (11.5)
#check Williams.Components.Cut.two_factors
#check Williams.Components.Cut.lag_run
#check Williams.Components.prepared_product

-- Equation (11.6)
#check Williams.Components.transport
#check Williams.Components.deep_cuts
#check Williams.Components.residual_eq

-- Equation (11.7)
#check Williams.Components.start_eq
#check Williams.Components.finish_eq
#check Williams.Components.balance
#check Williams.Components.initial_entry

-- Equation (11.8)
#check Williams.Components.guard_later
#check Williams.Components.guard_all
#check Williams.Components.pay_block

-- Equation (12.1)
#check WilliamsSSE.Paper.Clearing.Reads

-- Equation (12.2)
#check Williams.PositiveDelay.weight_left
#check Williams.PositiveDelay.weight_right

-- Equation (12.3)
#check Williams.PositiveDelay.weighted_sum
#check Williams.PositiveDelay.weighted_delay

-- Equation (12.4)
#check WilliamsSSE.Paper.Corner.Pair
#check WilliamsSSE.Paper.OrderLocalization.ofPair

-- Equation (15.2)
#check WilliamsSSE.Paper.AffineLabels.regraded_mul
#check WilliamsSSE.SG.WordCost.add
#check WilliamsSSE.SG.same_group

-- Equation (17.1)
#check WilliamsSSE.Lattice.gap
#check WilliamsSSE.Order.amp
#check WilliamsSSE.Lattice.coordinate
#check WilliamsSSE.Order.coordinates

-- Equation (17.2)
#check WilliamsSSE.Lattice.projection
#check WilliamsSSE.Paper.Forms.work
#check WilliamsSSE.Paper.Forms.bound
#check WilliamsSSE.Paper.Forms.dual_cap
#check WilliamsSSE.Paper.Forms.limit
#check WilliamsSSE.Paper.Forms.order_splits

-- Equation (17.3)
#check WilliamsSSE.Paper.Forms.height
#check WilliamsSSE.Paper.Forms.sizeCap
#check WilliamsSSE.Paper.Forms.cap
#check WilliamsSSE.Paper.Forms.transition
#check WilliamsSSE.Paper.Forms.exact_transition

-- Equation (18.3)
#check WilliamsSSE.PositiveRule.Triangle
#check Williams.StationaryTriangles.MatrixRule.triangle

-- Equation (18.4)
#check Williams.Layer.opp_product
#check Williams.Layer.opp_move

-- Equation (18.5)
#check Williams.Layer.const_opp
#check Williams.Layer.conj_op_minus
#check Williams.Layer.conj_op_plus

-- Equation (18.7)
#check WilliamsSSE.Paper.SchurLift.left
#check WilliamsSSE.Paper.SchurLift.right
#check WilliamsSSE.Paper.SchurLift.eliminate
#check WilliamsSSE.Paper.SchurLift.diagWord
#check WilliamsSSE.Paper.SchurLift.lift
#check WilliamsSSE.Paper.SchurLift.normalizer

-- Equation (18.8)
#check WilliamsSSE.Delay.row_relation
#check WilliamsSSE.Delay.col_relation
#check WilliamsSSE.Delay.row_change
#check WilliamsSSE.Delay.col_change
#check WilliamsSSE.Delay.nil

-- Equation (19.1)
#check WilliamsSSE.Paper.Scan.crossing

-- Equation (19.3)
#check WilliamsSSE.Paper.Euler.euler
#check WilliamsSSE.Paper.Euler.coord
#check WilliamsSSE.Paper.Transport.Blueprint.euler

-- Equation (19.4)
#check WilliamsSSE.Paper.Sorting.vertexCost

-- Equation (19.6)
#check WilliamsSSE.Paper.Euler.phi_formula
#check WilliamsSSE.Paper.Euler.phi_monomial
#check WilliamsSSE.Paper.Euler.symbol_basis

-- Equation (19.7)
#check WilliamsSSE.Paper.Euler.system
#check WilliamsSSE.Paper.Euler.system_unique
#check WilliamsSSE.Paper.Euler.value
#check WilliamsSSE.Paper.Euler.formula

-- Equation (19.8)
#check WilliamsSSE.Paper.Residues.Terminal

-- Equation (20.1)
#check WilliamsSSE.Paper.PerronTest.cramer_rule

-- Equation (20.2)
#check WilliamsSSE.Paper.Prescription.full_label

-- Equation (20.4)
#check WilliamsSSE.Paper.Orbit.value
#check WilliamsSSE.Paper.Orbit.finite_limit
