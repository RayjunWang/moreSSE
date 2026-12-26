# Manuscript and Lean concordance

This guide follows the numbering in the [single-file manuscript](pdf/sse-decidability-identification.tex). Each link opens the declaration in its source file. The [equation index](Formulas.md) covers the numbered displays. The [statement list](Statements.lean) prints the types in paper order. The [dependency audit](VerifyManuscript.lean) checks the imported declarations for axioms.

The [overview theorem](Paper/MainResults.lean) places the decisions, the lag estimate and the conditional identification statement side by side. Only its last clause uses the distributional hypothesis.

**Direct** means a theorem or explicit family of theorems states the result in the indicated model. **Combined** records the steps that give a result across several declarations. **Conditional** identifies an explicit mathematical assumption.

These are mathematical correspondences. Lean checks the declarations, without parsing the English prose or verifying the bibliography or historical assertions. The number of declarations in the dependency audit includes automatically generated auxiliaries.

## Conventions

- For a word from A to B, the forward rectangle acts on columns from the module of B to the module of A. The forward column action g is its inverse. The `Forward` namespace uses g and the periodic bijection in the paper’s direction. The `Obstruction` namespace takes the inverse column action and its value on the reversed pair is the negative of the forward value.
- A vector at level m has m slots indexed from zero. Slot i lives modulo i + 1. The first slot is trivial. The change of basis `Obstruction.read` sends a unit rotation to minus the corresponding Dennis–Stein generator. The change of basis `Forward.symbols` sends a unit sign-gyration coordinate to the positive generator.
- A binary input lists its matrix entries. Space and time bounds use the encodings and machines in the linked files. The bound in Theorem 21.1 answers the running-time alternative of Problem 4.1 of Note 181.
- The identification result is conditional on the search hypothesis for the exact sampler. The proof uses polynomial-size circuit families. It does not establish the hardness hypothesis.

## Sections

- [1. Statement and structure of the decision](#section-1)
- [2. Stationary actions and positive graph operations](#section-2)
- [3. The finite relative character](#section-3)
- [4. Restriction to short periodic orbits](#section-4)
- [5. Matching the return at one vertex](#section-5)
- [6. Equal low terms and positive high terms](#section-6)
- [7. Lifting a prescribed isomorphism on the marks](#section-7)
- [8. A real path with fixed determinant](#section-8)
- [9. Integral approximation with an exact endpoint](#section-9)
- [10. From integral paths to positive words](#section-10)
- [11. Returning to original time and joining components](#section-11)
- [12. Selecting all component actions simultaneously](#section-12)
- [13. The algorithm and its termination](#section-13)
- [14. Consequences and checks on the criterion](#section-14)
- [15. Counting the strong classes inside a shift equivalence class](#section-15)
- [16. An exact factorial example](#section-16)
- [17. An explicit lattice algorithm](#section-17)
- [18. An alternative test by sign-gyration](#section-18)
- [19. Evaluation by successive pivots](#section-19)
- [20. The cost of testing a given action](#section-20)
- [21. Space for the unrestricted decision](#section-21)
- [22. An SSE-based zero-knowledge identification](#section-22)

<a id="results"></a>

## Main results

[Decision](#claim-1-1) · [Mixing criterion](#claim-1-2) · [Complexity](#claim-21-1) · [Lag](#claim-21-2) · [Conditional identification](#claim-22-1)

<a id="section-1"></a>

## 1. Statement and structure of the decision

<a id="claim-1-words"></a>

### Equation (1.1) · The two products of a given word and all four lag identities

[TeX line 136](pdf/sse-decidability-identification.tex#L136) · [Lean statements](Statements.lean#L12) · **Direct**

The checker reads the same word as the solver returns. Acceptance is equivalent to there being a unique pair of products of that word satisfying all four equations, with the reverse product in the opposite order. The lag can be chosen to be the maximum of one and the length of the word, which also accounts for equal endpoints and the empty word.

**Theorems**  
[`WilliamsSSE.Checks.decode_surjective`](Solutions/Sol_WilliamsSSE_direct.lean#L13413) · [`WilliamsSSE.Checks.accepts_prim`](Solutions/Sol_WilliamsSSE_direct.lean#L15375) · [`WilliamsSSE.Checks.accepts_iff`](Solutions/Sol_WilliamsSSE_direct.lean#L15355) · [`WilliamsSSE.Paper.Words.Products.lag`](Paper/Products.lean#L24) · [`WilliamsSSE.Paper.Words.Products.join`](Paper/Products.lean#L37)  
[`WilliamsSSE.Paper.Words.Products.reverse`](Paper/Products.lean#L45) · [`WilliamsSSE.Paper.Words.unique_pair`](Paper/WordPair.lean#L16) · [`WilliamsSSE.Paper.Words.inspect_ok`](Paper/WordCheck.lean#L27) · [`WilliamsSSE.Paper.Words.products_iff`](Paper/ProductsChecked.lean#L15) · [`WilliamsSSE.Paper.Words.checked_products`](Paper/ProductsChecked.lean#L30)  
[`WilliamsSSE.Paper.Words.positive_lag`](Paper/ProductsChecked.lean#L34) · [`WilliamsSSE.Paper.Words.checked_solver`](Paper/ProductsChecked.lean#L46) · [`WilliamsSSE.sse_implies_shiftEquivalent`](Solutions/Sol_WilliamsSSE_direct.lean#L15302)  

**Definitions and data**  
[`WilliamsSSE.Square`](Definitions/Def_WilliamsSSE_Matrices.lean#L8) · [`WilliamsSSE.Code`](Definitions/Def_WilliamsSSE_Matrices.lean#L10) · [`WilliamsSSE.rectangle`](Definitions/Def_WilliamsSSE_Matrices.lean#L12) · [`WilliamsSSE.decode`](Definitions/Def_WilliamsSSE_Matrices.lean#L15) · [`WilliamsSSE.Elementary`](Definitions/Def_WilliamsSSE_Matrices.lean#L18)  
[`WilliamsSSE.SSE`](Definitions/Def_WilliamsSSE_Matrices.lean#L22) · [`WilliamsSSE.Word`](Definitions/Def_WilliamsSSE_Words.lean#L7) · [`WilliamsSSE.ValidWord`](Definitions/Def_WilliamsSSE_Words.lean#L9) · [`WilliamsSSE.Checks.accepts`](Solutions/Sol_WilliamsSSE_direct.lean#L15352) · [`WilliamsSSE.Paper.Words.Products`](Paper/Products.lean#L15)  
[`WilliamsSSE.Paper.Words.inspect`](Paper/WordCheck.lean#L13) · [`WilliamsSSE.Paper.Words.Reads`](Paper/ProductsChecked.lean#L10) · [`WilliamsSSE.AtLag`](Solutions/Sol_WilliamsSSE_direct.lean#L15264) · [`WilliamsSSE.ShiftEquivalent`](Definitions/Def_WilliamsSSE_Matrices.lean#L25)  

<a id="claim-1-1"></a>

### Theorem 1.1 · Decision and a returned positive word

[PDF p. 2](pdf/sse-decidability-identification.pdf#page=2) · [TeX line 146](pdf/sse-decidability-identification.tex#L146) · [Lean statements](Statements.lean#L41) · **Direct**

The input is a pair of codes for finite square matrices, allowing size zero. The total computable function returns an optional list of rectangular factors. Both the success equivalence and validity of every returned word are proved. The decision predicate on list codes is primitive recursive.

**Theorems**  
[`WilliamsSSE.strongShiftEquivalence_decidable`](SSE.lean#L8) · [`WilliamsSSE.Paper.Recognize.solver`](Paper/OracleSolver.lean#L35) · [`WilliamsSSE.Checks.valid_iff_sse`](Solutions/Sol_WilliamsSSE_direct.lean#L13417) · [`WilliamsSSE.Paper.Machine.Bit.BoundedRun.primitive_decision`](Paper/BoundedDecider.lean#L31)  

**Definitions and data**  
[`WilliamsSSE.Paper.Recognize.solve`](Paper/OracleSolver.lean#L32) · [`WilliamsSSE.Paper.Recognize.existsAt`](Paper/OracleComplete.lean#L33)  

<a id="claim-1-2"></a>

### Theorem 1.2 · Mixing criterion, with optional periodic data

[PDF p. 3](pdf/sse-decidability-identification.pdf#page=3) · [TeX line 215](pdf/sse-decidability-identification.tex#L215) · [Lean statements](Statements.lean#L49) · **Direct**

Forward.WordValue uses the first rectangle to represent the inverse column map. Forward.delta pairs the forward column map with the given periodic bijection and uses the paper’s symbol basis. The tail bound excludes the one fixed point. The final statement takes a bijection of the actual sets of paths returning within the cutoff. Commutation with just one shift suffices. The subgroup is exactly the image of the periodic permutations. The ordinary realization test takes a signed lag presentation of the inverse column map and computes its own cutoff. The marked test takes a cutoff and the sign-gyration list of the supplied finite map. Both are total computable tests with the stated correctness hypotheses.

**Theorems**  
[`WilliamsSSE.Paper.Obstruction.mixing`](Paper/ObstructionLaws.lean#L43) · [`WilliamsSSE.Paper.Obstruction.names`](Paper/ObstructionGroup.lean#L29) · [`WilliamsSSE.Paper.Obstruction.quotient`](Paper/ObstructionGroup.lean#L64) · [`WilliamsSSE.Paper.Obstruction.add`](Paper/ObstructionLaws.lean#L29) · [`WilliamsSSE.Paper.Obstruction.compose`](Paper/ObstructionLaws.lean#L21)  
[`WilliamsSSE.Paper.Obstruction.stops`](Paper/ObstructionLaws.lean#L56) · [`WilliamsSSE.Paper.Stationary.StationaryIso.single_vector`](Paper/SignedVector.lean#L85) · [`WilliamsSSE.Paper.Transport.sg_comparison`](Paper/TransportDelta.lean#L80) · [`WilliamsSSE.Paper.Forward.primitive`](Paper/ForwardPrescribed.lean#L28) · [`WilliamsSSE.Paper.Forward.comparison`](Paper/ForwardDelta.lean#L34)  
[`WilliamsSSE.Paper.Forward.inverse`](Paper/ForwardDelta.lean#L27) · [`WilliamsSSE.Paper.Forward.compose`](Paper/ForwardMixing.lean#L19) · [`WilliamsSSE.Paper.Forward.change`](Paper/ForwardMixing.lean#L13) · [`WilliamsSSE.Paper.Conjugacy.include_least`](Paper/ShortPaths.lean#L26) · [`WilliamsSSE.Paper.Conjugacy.has_phase`](Paper/ShortPaths.lean#L35)  
[`WilliamsSSE.Paper.Conjugacy.short_finite`](Paper/ShortPaths.lean#L68) · [`WilliamsSSE.Paper.Conjugacy.ShortMap.least`](Paper/ShortTranslation.lean#L62) · [`WilliamsSSE.Paper.Conjugacy.ShortMap.tables_comp`](Paper/ShortGroup.lean#L21) · [`WilliamsSSE.Paper.Conjugacy.ShortMap.tables_back`](Paper/ShortGroup.lean#L31) · [`WilliamsSSE.Paper.Conjugacy.ShortMap.character_comp`](Paper/ShortImage.lean#L22)  
[`WilliamsSSE.Paper.Conjugacy.ShortMap.character_inverse`](Paper/ShortImage.lean#L28) · [`WilliamsSSE.Paper.Conjugacy.ShortMap.image`](Paper/ShortImage.lean#L34) · [`WilliamsSSE.Paper.Conjugacy.prescribed_iff`](Paper/ShortRealize.lean#L31) · [`WilliamsSSE.Paper.Conjugacy.prescribed_mixing`](Paper/ShortMixing.lean#L17) · [`WilliamsSSE.Paper.Conjugacy.actual_count`](Paper/ShortCount.lean#L18)  
[`WilliamsSSE.Paper.Conjugacy.all_later`](Paper/ShortCount.lean#L31) · [`WilliamsSSE.Paper.Conjugacy.short_card`](Paper/ShortCount.lean#L39) · [`WilliamsSSE.Paper.Conjugacy.mixing_paths`](Paper/ShortCriterion.lean#L21) · [`WilliamsSSE.Paper.Conjugacy.finite_cutoff`](Paper/ShortCriterion.lean#L42) · [`WilliamsSSE.Paper.CharacterAlgorithm.covers`](Paper/CharacterCoverage.lean#L25)  
[`WilliamsSSE.Paper.CharacterAlgorithm.algorithm`](Paper/CharacterOutput.lean#L36) · [`WilliamsSSE.Paper.CharacterAlgorithm.Membership.primitive`](Paper/CharacterTest.lean#L43) · [`WilliamsSSE.Paper.CharacterAlgorithm.Returns.zero`](Paper/CharacterDecisions.lean#L17) · [`WilliamsSSE.Paper.CharacterAlgorithm.Returns.marked`](Paper/CharacterDecisions.lean#L31) · [`WilliamsSSE.Paper.CharacterAlgorithm.stop_prim`](Paper/CharacterCutoff.lean#L16)  
[`WilliamsSSE.Paper.CharacterAlgorithm.ordinary_computable`](Paper/CharacterCutoff.lean#L25) · [`WilliamsSSE.Paper.CharacterAlgorithm.realization`](Paper/CharacterCutoff.lean#L29) · [`WilliamsSSE.Paper.CharacterAlgorithm.prescribed`](Paper/CharacterPrescribed.lean#L21)  

**Definitions and data**  
[`WilliamsSSE.Paper.Layers.coordinates`](Paper/Coordinates.lean#L99) · [`WilliamsSSE.Paper.Conjugacy.ShortPaths`](Paper/ShortPaths.lean#L16) · [`WilliamsSSE.Paper.Conjugacy.includePhase`](Paper/ShortPaths.lean#L23) · [`WilliamsSSE.Paper.Conjugacy.assemblePhases`](Paper/ShortPaths.lean#L53) · [`WilliamsSSE.Paper.Conjugacy.ShortMap`](Paper/ShortTranslation.lean#L28)  
[`WilliamsSSE.Paper.Conjugacy.ShortMap.tables`](Paper/ShortRestriction.lean#L38) · [`WilliamsSSE.Paper.Conjugacy.ShortMap.matchEquiv`](Paper/ShortAssembly.lean#L64) · [`WilliamsSSE.Paper.Conjugacy.ShortMap.character`](Paper/ShortImage.lean#L19) · [`WilliamsSSE.Paper.Conjugacy.Prescribed`](Paper/ShortRealize.lean#L20) · [`WilliamsSSE.Paper.CharacterAlgorithm.target`](Paper/CharacterPrescribed.lean#L18)  

<a id="claim-1-conjugacy"></a>

### Section 1, two-sided shifts · Williams’ classification of two-sided shifts

[TeX line 351](pdf/sse-decidability-identification.tex#L351) · [Lean statements](Statements.lean#L99) · **Direct**

The spaces of paths use the product topology of finite discrete alphabets. The equivalence concerns a homeomorphism commuting with one shift. There are no positivity or essentiality restrictions. The final machine acts directly on the two encoded matrices. The Boolean conjugacy test on matrix codes is primitive recursive.

**Theorems**  
[`WilliamsSSE.Paper.Conjugacy.topological_iff`](Paper/BilateralTopology.lean#L16) · [`WilliamsSSE.Paper.Conjugacy.edge_step`](Paper/BilateralEdges.lean#L20) · [`WilliamsSSE.Paper.Conjugacy.along`](Paper/BilateralChain.lean#L28) · [`WilliamsSSE.Paper.Conjugacy.split_step`](Paper/BilateralCopies.lean#L21) · [`WilliamsSSE.Paper.Conjugacy.drop_forward`](Paper/BilateralNext.lean#L22)  
[`WilliamsSSE.Paper.Conjugacy.drop_inverse`](Paper/BilateralShorten.lean#L13) · [`WilliamsSSE.Paper.Conjugacy.reduce`](Paper/BilateralShorten.lean#L26) · [`WilliamsSSE.Paper.Conjugacy.trim`](Paper/BilateralTrim.lean#L13) · [`WilliamsSSE.Paper.Conjugacy.Full.pair`](Paper/BilateralExtend.lean#L40) · [`WilliamsSSE.Paper.Conjugacy.LocalPair.sse_full`](Paper/BilateralFull.lean#L28)  
[`WilliamsSSE.Paper.Conjugacy.BlockEquivalent.sse`](Paper/BilateralFull.lean#L52) · [`WilliamsSSE.Paper.Conjugacy.classification`](Paper/BilateralWilliams.lean#L17) · [`WilliamsSSE.Paper.Conjugacy.computable_conjugacy`](Paper/BilateralWilliams.lean#L21) · [`WilliamsSSE.Paper.Conjugacy.conjugacy_machine`](Paper/BilateralDecision.lean#L14) · [`WilliamsSSE.Paper.Machine.Bit.BoundedRun.primitive_edge_shifts`](Paper/BoundedShifts.lean#L16)  

**Definitions and data**  
[`WilliamsSSE.Paper.Conjugacy.Conjugate`](Paper/BilateralTopology.lean#L11)  

<a id="claim-1-lists"></a>

### Section 1, forbidden words · Conjugacy on lists of forbidden words

[TeX line 449](pdf/sse-decidability-identification.tex#L449) · [Lean statements](Statements.lean#L117) · **Direct**

The first number gives the alphabet size. A finite list can contain repeated words, the empty word or words with out-of-range letters. The test is computable on two such presentations. The complexity theorem measures the size of an explicit pair of matrices. The result also has a primitive recursive proof by translation to the matrix decision.

**Theorems**  
[`WilliamsSSE.Paper.Conjugacy.SFT.words_iff`](Paper/SftLists.lean#L20) · [`WilliamsSSE.Paper.Conjugacy.SFT.unique`](Paper/SftLists.lean#L37) · [`WilliamsSSE.Paper.Conjugacy.SFT.width_le`](Paper/SftLists.lean#L61) · [`WilliamsSSE.Paper.Conjugacy.SFT.encode_shift`](Paper/SftGraph.lean#L40) · [`WilliamsSSE.Paper.Conjugacy.SFT.recover_block`](Paper/SftOverlap.lean#L44)  
[`WilliamsSSE.Paper.Conjugacy.SFT.equivalent_iff`](Paper/SftConjugacy.lean#L23) · [`WilliamsSSE.Paper.Conjugacy.SFT.block_edges`](Paper/SftEdges.lean#L56) · [`WilliamsSSE.Paper.Conjugacy.SFT.words_prim`](Paper/SftPrimitive.lean#L24) · [`WilliamsSSE.Paper.Conjugacy.SFT.overlap_prim`](Paper/SftPrimitive.lean#L66) · [`WilliamsSSE.Paper.Conjugacy.SFT.incidence_effective`](Paper/SftCode.lean#L19)  
[`WilliamsSSE.Paper.Conjugacy.SFT.code_prim`](Paper/SftCode.lean#L37) · [`WilliamsSSE.Paper.Conjugacy.SFT.decoded`](Paper/SftCode.lean#L40) · [`WilliamsSSE.Paper.Conjugacy.SFT.classification_lists`](Paper/SftDecision.lean#L15) · [`WilliamsSSE.Paper.Conjugacy.SFT.computable_lists`](Paper/SftDecision.lean#L23) · [`WilliamsSSE.Paper.Machine.Bit.BoundedRun.primitive_forbidden`](Paper/BoundedShifts.lean#L20)  

**Definitions and data**  
[`WilliamsSSE.Paper.Conjugacy.SFT.Presentation`](Paper/SftLists.lean#L12) · [`WilliamsSSE.Paper.Conjugacy.SFT.words`](Paper/SftLists.lean#L16) · [`WilliamsSSE.Paper.Conjugacy.SFT.Legal`](Paper/SftBlock.lean#L38) · [`WilliamsSSE.Paper.Conjugacy.SFT.graph`](Paper/SftGraph.lean#L15) · [`WilliamsSSE.Paper.Conjugacy.SFT.encode`](Paper/SftGraph.lean#L29)  
[`WilliamsSSE.Paper.Conjugacy.SFT.read`](Paper/SftOverlap.lean#L48) · [`WilliamsSSE.Paper.Conjugacy.SFT.blockEquiv`](Paper/SftOverlap.lean#L53) · [`WilliamsSSE.Paper.Conjugacy.SFT.homeo`](Paper/SftContinuity.lean#L27) · [`WilliamsSSE.Paper.Conjugacy.SFT.Equivalent`](Paper/SftConjugacy.lean#L13)  

<a id="section-2"></a>

## 2. Stationary actions and positive graph operations

<a id="claim-2-limit"></a>

### Section 2, stationary modules · The stationary limit and the polynomial presentation

[TeX line 536](pdf/sse-decidability-identification.tex#L536) · [Lean statements](Statements.lean#L143) · **Direct**

There is an integral linear equivalence between the actual direct limit and the quotient by the polynomial matrix I − tA. The image of a column at level i is t to the power i times that column. A map commutes with time exactly when it corresponds to a polynomial-linear map. The rank bound and the inverse time formula include the empty matrix.

**Theorems**  
[`WilliamsSSE.Paper.Stationary.represent`](Paper/Limit.lean#L42) · [`WilliamsSSE.Paper.Stationary.raise_by`](Paper/Limit.lean#L49) · [`WilliamsSSE.Paper.Stationary.eventual`](Paper/Limit.lean#L53) · [`WilliamsSSE.Paper.Stationary.time_unit`](Paper/Limit.lean#L119) · [`WilliamsSSE.Paper.Stationary.torsion_free`](Paper/SignedMaps.lean#L27)  
[`WilliamsSSE.Paper.Stationary.columnModel`](Paper/StationaryCoker.lean#L16) · [`WilliamsSSE.Paper.Stationary.send_raise`](Paper/StationaryCoker.lean#L26) · [`WilliamsSSE.Paper.Stationary.onto_level`](Paper/StationaryCoker.lean#L36) · [`WilliamsSSE.Paper.Stationary.onto_bijective`](Paper/StationaryPresentation.lean#L14) · [`WilliamsSSE.Paper.Stationary.presentation_at`](Paper/StationaryPresentation.lean#L32)  
[`WilliamsSSE.Paper.Stationary.presentation_time`](Paper/StationaryPresentation.lean#L36) · [`WilliamsSSE.Paper.Stationary.presentation_action`](Paper/StationaryPresentation.lean#L41) · [`WilliamsSSE.Paper.Stationary.transfer_smul`](Paper/StationaryLinear.lean#L22) · [`WilliamsSSE.Paper.Stationary.polynomial_iff`](Paper/StationaryLinear.lean#L38) · [`WilliamsSSE.Paper.Stationary.rank_le`](Paper/StationaryRank.lean#L14)  
[`WilliamsSSE.Paper.Stationary.inverse_time`](Paper/StationaryRank.lean#L18) · [`WilliamsSSE.Paper.Stationary.shift_unit`](Paper/StationaryRank.lean#L23) · [`WilliamsSSE.Bridge.Model.travel`](Solutions/Sol_WilliamsSSE_direct.lean#L60506) · [`WilliamsSSE.Bridge.Model.dies`](Solutions/Sol_WilliamsSSE_direct.lean#L60572) · [`WilliamsSSE.Bridge.Model.eventually`](Solutions/Sol_WilliamsSSE_direct.lean#L60528)  
[`WilliamsSSE.Bridge.Model.rank`](Solutions/Sol_WilliamsSSE_direct.lean#L60617)  

**Definitions and data**  
[`WilliamsSSE.Paper.Stationary.D`](Paper/Limit.lean#L37) · [`WilliamsSSE.Paper.Stationary.atLevel`](Paper/Limit.lean#L39) · [`WilliamsSSE.Paper.Stationary.bond`](Paper/Limit.lean#L24) · [`WilliamsSSE.Paper.Stationary.cone`](Paper/Limit.lean#L73) · [`WilliamsSSE.Paper.Stationary.time`](Paper/Limit.lean#L83)  
[`WilliamsSSE.Paper.Stationary.Presentation`](Paper/StationaryCoker.lean#L14) · [`WilliamsSSE.Paper.Stationary.sendColumn`](Paper/StationaryCoker.lean#L19) · [`WilliamsSSE.Paper.Stationary.ontoPresentation`](Paper/StationaryCoker.lean#L33) · [`WilliamsSSE.Paper.Stationary.presentationEquiv`](Paper/StationaryPresentation.lean#L29) · [`WilliamsSSE.Bridge.Coker`](Solutions/Sol_WilliamsSSE_direct.lean#L60348)  
[`WilliamsSSE.Bridge.turn`](Solutions/Sol_WilliamsSSE_direct.lean#L60424)  

<a id="claim-2-rational"></a>

### Section 2, the rational stationary space and nonzero spectra · The rational stationary space and nonzero spectra

[TeX line 556](pdf/sse-decidability-identification.tex#L556) · [Lean statements](Statements.lean#L177) · **Direct**

The equivalence starts from the rational tensor product of the integral direct limit. It identifies the time operator with the inverse of the invertible restriction. Nonzero algebraic multiplicities agree after base change to any field, using the rectangular identity along a signed word.

**Theorems**  
[`WilliamsSSE.Paper.Stationary.stable_at`](Paper/RationalStable.lean#L24) · [`WilliamsSSE.Paper.Stationary.clock_comm`](Paper/RationalStable.lean#L35) · [`WilliamsSSE.Paper.Stationary.restrict_inj`](Paper/RationalStable.lean#L44) · [`WilliamsSSE.Paper.Stationary.clock_project`](Paper/RationalStable.lean#L55) · [`WilliamsSSE.Paper.Stationary.clock_power`](Paper/RationalLevels.lean#L29)  
[`WilliamsSSE.Paper.Stationary.stable_level`](Paper/RationalLimit.lean#L34) · [`WilliamsSSE.Paper.Stationary.stable_time`](Paper/RationalLimit.lean#L38) · [`WilliamsSSE.Paper.Stationary.stable_inj`](Paper/RationalLimit.lean#L43) · [`WilliamsSSE.Paper.Stationary.rational_clear`](Paper/RationalClear.lean#L14) · [`WilliamsSSE.Paper.Stationary.rationalMap_inj`](Paper/RationalClear.lean#L33)  
[`WilliamsSSE.Paper.Stationary.rationalMap_onto`](Paper/RationalSpan.lean#L25) · [`WilliamsSSE.Paper.Stationary.rational_tmul`](Paper/RationalSpan.lean#L36) · [`WilliamsSSE.Paper.Stationary.rational_time`](Paper/RationalSpan.lean#L42) · [`WilliamsSSE.Paper.Stationary.away_zero`](Paper/RationalSpectrum.lean#L20) · [`WilliamsSSE.Paper.Stationary.spectrum_step`](Paper/RationalSpectrum.lean#L26)  
[`WilliamsSSE.Paper.Stationary.spectrum_chain`](Paper/RationalSpectrum.lean#L33) · [`WilliamsSSE.Paper.Stationary.StationaryIso.multiplicity`](Paper/RationalSpectrum.lean#L44) · [`WilliamsSSE.Paper.Stationary.StationaryIso.word`](Paper/SignedLag.lean#L77) · [`WilliamsSSE.Paper.Stationary.StationaryIso.determinant`](Paper/SignedLag.lean#L104) · [`WilliamsSSE.Paper.Stationary.StationaryIso.trace`](Paper/SignedLag.lean#L109)  
[`WilliamsSSE.Paper.Stationary.StationaryIso.periods`](Paper/SignedLag.lean#L139)  

**Definitions and data**  
[`WilliamsSSE.Paper.Stationary.rationalClock`](Paper/RationalStable.lean#L18) · [`WilliamsSSE.Paper.Stationary.stableRange`](Paper/RationalStable.lean#L21) · [`WilliamsSSE.Paper.Stationary.projectStable`](Paper/RationalStable.lean#L29) · [`WilliamsSSE.Paper.Stationary.stableClock`](Paper/RationalStable.lean#L51) · [`WilliamsSSE.Paper.Stationary.rationalVector`](Paper/RationalLevels.lean#L14)  
[`WilliamsSSE.Paper.Stationary.slideBack`](Paper/RationalLevels.lean#L37) · [`WilliamsSSE.Paper.Stationary.stableEmbedding`](Paper/RationalLimit.lean#L29) · [`WilliamsSSE.Paper.Stationary.rationalEquiv`](Paper/RationalSpan.lean#L33)  

<a id="claim-2-cone"></a>

### Section 2, the cone and the scalar on the Perron functional · The cone and the scalar on the Perron functional

[TeX line 591](pdf/sse-decidability-identification.tex#L591) · [Lean statements](Statements.lean#L208) · **Direct**

The extremal argument supplies both positive eigenvectors. Contraction on the complement implies entrywise convergence. Evaluation detects the cone including zero. Every stationary isomorphism of primitive inputs scales the two evaluations by a nonzero real number whose sign characterizes ordered isomorphisms.

**Theorems**  
[`WilliamsSSE.Paper.Stationary.remainder`](Paper/PerronRemainder.lean#L15) · [`WilliamsSSE.Paper.Stationary.normalized`](Paper/PerronRemainder.lean#L31) · [`WilliamsSSE.Paper.Stationary.singleton_pair`](Paper/PerronNormalized.lean#L25) · [`WilliamsSSE.Paper.Stationary.positive_pair`](Paper/PerronNormalized.lean#L37) · [`WilliamsSSE.Paper.Stationary.PerronPair.left_power`](Paper/ConeColumn.lean#L32)  
[`WilliamsSSE.Paper.Stationary.PerronPair.scale`](Paper/ConeColumn.lean#L40) · [`WilliamsSSE.Paper.Stationary.PerronPair.compatible`](Paper/ConeFunctional.lean#L20) · [`WilliamsSSE.Paper.Stationary.PerronPair.eval_level`](Paper/ConeFunctional.lean#L30) · [`WilliamsSSE.Paper.Stationary.PerronPair.advance`](Paper/ConeFunctional.lean#L34) · [`WilliamsSSE.Paper.Stationary.PerronPair.column_limit`](Paper/ConeLimit.lean#L17)  
[`WilliamsSSE.Paper.Stationary.PerronPair.eventually_positive`](Paper/ConeLimit.lean#L25) · [`WilliamsSSE.Paper.Stationary.PerronPair.positive_dot`](Paper/ConeLimit.lean#L36) · [`WilliamsSSE.Paper.Stationary.PerronPair.cone_iff`](Paper/ConeLimit.lean#L47) · [`WilliamsSSE.Paper.Stationary.evaluate_samples`](Paper/ConeCoordinates.lean#L18) · [`WilliamsSSE.Paper.Stationary.PerronPair.linear_limit`](Paper/ConeCoordinates.lean#L29)  
[`WilliamsSSE.Paper.Stationary.Scaled.levels`](Paper/ConeScale.lean#L22) · [`WilliamsSSE.Paper.Stationary.Scaled.smaller`](Paper/ConeScale.lean#L35) · [`WilliamsSSE.Paper.Stationary.Scaled.leading`](Paper/ConeScale.lean#L54) · [`WilliamsSSE.Paper.Stationary.PerronPair.transport`](Paper/ConeMultiplier.lean#L20) · [`WilliamsSSE.Paper.Stationary.PerronPair.rate_eq`](Paper/ConeMultiplier.lean#L34)  
[`WilliamsSSE.Paper.Stationary.PerronPair.eval_map`](Paper/ConeMultiplier.lean#L46) · [`WilliamsSSE.Paper.Stationary.PerronPair.multiplier_ne_zero`](Paper/ConeMultiplier.lean#L53) · [`WilliamsSSE.Paper.Stationary.PerronPair.sign`](Paper/ConeSign.lean#L18) · [`WilliamsSSE.Paper.Stationary.primitive_sign`](Paper/ConeSign.lean#L41) · [`WilliamsSSE.Perron.best`](Solutions/Sol_WilliamsSSE_direct.lean#L46903)  
[`WilliamsSSE.Perron.exists_eigen`](Solutions/Sol_WilliamsSSE_direct.lean#L46984) · [`WilliamsSSE.Perron.both`](Solutions/Sol_WilliamsSSE_direct.lean#L47055) · [`WilliamsSSE.Perron.Both.shrink`](Solutions/Sol_WilliamsSSE_direct.lean#L47148) · [`WilliamsSSE.Perron.Both.decay`](Solutions/Sol_WilliamsSSE_direct.lean#L47237) · [`WilliamsSSE.Growth.bounded`](Solutions/Sol_WilliamsSSE_direct.lean#L21015)  

**Definitions and data**  
[`WilliamsSSE.Paper.Stationary.PerronPair`](Paper/PerronNormalized.lean#L15) · [`WilliamsSSE.Paper.Stationary.PerronPair.functional`](Paper/ConeFunctional.lean#L27) · [`WilliamsSSE.Paper.Stationary.samples`](Paper/ConeCoordinates.lean#L15) · [`WilliamsSSE.Paper.Stationary.Scaled`](Paper/ConeScale.lean#L15) · [`WilliamsSSE.Paper.Stationary.PerronPair.multiplier`](Paper/ConeMultiplier.lean#L42)  

<a id="claim-2-estimate"></a>

### Section 2, closed paths, strict dominance and the least-period error bound · Closed paths, strict dominance and the least-period error bound

[TeX line 637](pdf/sse-decidability-identification.tex#L637) · [Lean statements](Statements.lean#L245) · **Direct**

The trace is the sum of eigenvalue powers, with algebraic multiplicities. The proof removes one root at a time. For any allowed radius the absolute error for the number of points of least period d is at most m times (1 + r/(r−1)) times the d-th power of the radius. The estimate holds from d = 1.

**Theorems**  
[`WilliamsSSE.Paper.PeriodEstimate.char_product`](Paper/RootDeletion.lean#L24) · [`WilliamsSSE.Paper.PeriodEstimate.rank_one`](Paper/RootDeletion.lean#L29) · [`WilliamsSSE.Paper.PeriodEstimate.char_delete`](Paper/RootDeletion.lean#L33) · [`WilliamsSSE.Paper.PeriodEstimate.roots_delete`](Paper/RootDeletion.lean#L41) · [`WilliamsSSE.Paper.PeriodEstimate.remove`](Paper/RootComponent.lean#L21)  
[`WilliamsSSE.Paper.PeriodEstimate.component`](Paper/RootComponent.lean#L26) · [`WilliamsSSE.Paper.PeriodEstimate.trace_delete`](Paper/RootComponent.lean#L55) · [`WilliamsSSE.Paper.PeriodEstimate.nil_root`](Paper/RootTrace.lean#L14) · [`WilliamsSSE.Paper.PeriodEstimate.trace_formula`](Paper/RootTrace.lean#L49) · [`WilliamsSSE.Paper.PeriodEstimate.trace_bound`](Paper/RootBound.lean#L25)  
[`WilliamsSSE.Paper.PeriodEstimate.gap`](Paper/RootGap.lean#L28) · [`WilliamsSSE.Paper.PeriodEstimate.residual_root`](Paper/RootGap.lean#L42) · [`WilliamsSSE.Paper.PeriodEstimate.Dominant.root_gap`](Paper/RootProjection.lean#L36) · [`WilliamsSSE.Paper.PeriodEstimate.Dominant.trace_split`](Paper/RootProjection.lean#L53) · [`WilliamsSSE.Paper.PeriodEstimate.Dominant.trace_error`](Paper/RootProjection.lean#L60)  
[`WilliamsSSE.Paper.PeriodEstimate.projection`](Paper/RootCast.lean#L52) · [`WilliamsSSE.Paper.PeriodEstimate.roots`](Paper/RootSimple.lean#L22) · [`WilliamsSSE.Paper.PeriodEstimate.tail_spectrum`](Paper/RootSimple.lean#L37) · [`WilliamsSSE.Paper.PeriodEstimate.simple`](Paper/RootSimple.lean#L43) · [`WilliamsSSE.Paper.PeriodEstimate.strict`](Paper/RootSimple.lean#L58)  
[`WilliamsSSE.Paper.PeriodEstimate.has_radius`](Paper/PeriodRadius.lean#L46) · [`WilliamsSSE.Paper.PeriodEstimate.trace_cap`](Paper/PeriodRadius.lean#L51) · [`WilliamsSSE.Paper.PeriodEstimate.trace_estimate`](Paper/PeriodRadius.lean#L56) · [`WilliamsSSE.Paper.PeriodEstimate.orbit_identity`](Paper/PeriodExcess.lean#L26) · [`WilliamsSSE.Paper.PeriodEstimate.divisor_card`](Paper/PeriodExcess.lean#L39)  
[`WilliamsSSE.Paper.PeriodEstimate.excess_cap`](Paper/PeriodExcess.lean#L47) · [`WilliamsSSE.Paper.PeriodEstimate.half_power`](Paper/PeriodError.lean#L23) · [`WilliamsSSE.Paper.PeriodEstimate.geometric_error`](Paper/PeriodError.lean#L32) · [`WilliamsSSE.Paper.PeriodEstimate.orbit_estimate`](Paper/PeriodError.lean#L40) · [`WilliamsSSE.Streams.trace_eq_sum`](Solutions/Sol_WilliamsSSE_direct.lean#L20189)  
[`WilliamsSSE.Periods.count_orbits`](Solutions/Sol_WilliamsSSE_direct.lean#L18500) · [`WilliamsSSE.Growth.small_count`](Solutions/Sol_WilliamsSSE_direct.lean#L20431) · [`WilliamsSSE.Paper.Conjugacy.fixed_count`](Paper/PeriodPaths.lean#L15) · [`WilliamsSSE.Paper.Conjugacy.divisor_sum`](Paper/PeriodPaths.lean#L19) · [`WilliamsSSE.Paper.Conjugacy.fixed_orbits`](Paper/PeriodPaths.lean#L26)  

**Definitions and data**  
[`WilliamsSSE.Paper.PeriodEstimate.spectralSum`](Paper/RootTrace.lean#L34) · [`WilliamsSSE.Paper.PeriodEstimate.Dominant`](Paper/RootProjection.lean#L16) · [`WilliamsSSE.Paper.PeriodEstimate.Radius`](Paper/PeriodRadius.lean#L20) · [`WilliamsSSE.Paper.PeriodEstimate.orbitCount`](Paper/PeriodExcess.lean#L21) · [`WilliamsSSE.Paper.PeriodEstimate.excess`](Paper/PeriodExcess.lean#L23)  
[`WilliamsSSE.Paper.PeriodEstimate.error`](Paper/PeriodError.lean#L21)  

<a id="claim-2-minimum"></a>

### Section 2, an effective cutoff for two orbits and the least cutoff for one · An effective cutoff for two orbits and the least cutoff for one

[TeX line 680](pdf/sse-decidability-identification.tex#L680) · [Lean statements](Statements.lean#L288) · **Direct**

Integer inequalities give thresholds for one or two orbits of each later least period. The finite count subtracts proper-divisor terms. The returned cutoff is the least N at least two such that every d greater than N occurs. PeriodExamples.lean checks missing least periods and the distinction between counts of points and of orbits.

**Theorems**  
[`WilliamsSSE.Paper.PeriodEstimate.mass_lower`](Paper/PeriodInteger.lean#L29) · [`WilliamsSSE.Paper.PeriodEstimate.excess_integer`](Paper/PeriodInteger.lean#L38) · [`WilliamsSSE.Paper.PeriodEstimate.growth_from`](Paper/PeriodInteger.lean#L50) · [`WilliamsSSE.Paper.PeriodEstimate.one_or_more`](Paper/PeriodCutoff.lean#L22) · [`WilliamsSSE.Paper.PeriodEstimate.two_exp`](Paper/PeriodCutoff.lean#L47)  
[`WilliamsSSE.Paper.PeriodEstimate.two_or_more`](Paper/PeriodCutoff.lean#L58) · [`WilliamsSSE.Paper.PeriodEstimate.two_tail`](Paper/PeriodCutoff.lean#L74) · [`WilliamsSSE.Paper.PeriodEstimate.tally_eq`](Paper/PeriodMinimum.lean#L26) · [`WilliamsSSE.Paper.PeriodEstimate.orbits_eq`](Paper/PeriodMinimum.lean#L41) · [`WilliamsSSE.Paper.PeriodEstimate.cutoff_iff`](Paper/PeriodMinimum.lean#L48)  
[`WilliamsSSE.Paper.PeriodEstimate.least_cut`](Paper/PeriodMinimum.lean#L72) · [`WilliamsSSE.Paper.PeriodEstimate.mixed_square`](Paper/PeriodExample.lean#L14) · [`WilliamsSSE.Paper.PeriodEstimate.mixed_cube`](Paper/PeriodExample.lean#L20) · [`WilliamsSSE.Paper.PeriodEstimate.mixed_six`](Paper/PeriodExample.lean#L26) · [`WilliamsSSE.Paper.PeriodEstimate.mixed_count`](Paper/PeriodExample.lean#L30)  
[`WilliamsSSE.Paper.PeriodEstimate.return_example`](Paper/PeriodExample.lean#L47) · [`WilliamsSSE.Growth.later`](Solutions/Sol_WilliamsSSE_direct.lean#L20342) · [`WilliamsSSE.Growth.geometric`](Solutions/Sol_WilliamsSSE_direct.lean#L20363) · [`WilliamsSSE.Paper.Primitive.twice`](Paper/PrimitivePower.lean#L56) · [`WilliamsSSE.Paper.Primitive.large`](Paper/PrimitiveCut.lean#L15)  
[`WilliamsSSE.Paper.Primitive.quadratic_tail`](Paper/PrimitiveCut.lean#L77) · [`WilliamsSSE.Paper.Conjugacy.count_paths`](Paper/PeriodPaths.lean#L31) · [`WilliamsSSE.Paper.Conjugacy.path_minimum`](Paper/PeriodPaths.lean#L35) · [`WilliamsSSE.Paper.Conjugacy.least_period_cut`](Paper/PeriodPaths.lean#L40)  

**Definitions and data**  
[`WilliamsSSE.Paper.PeriodEstimate.twiceCut`](Paper/PeriodCutoff.lean#L45) · [`WilliamsSSE.Paper.PeriodEstimate.tally`](Paper/PeriodMinimum.lean#L22) · [`WilliamsSSE.Paper.PeriodEstimate.orbits`](Paper/PeriodMinimum.lean#L39) · [`WilliamsSSE.Paper.PeriodEstimate.lastMissing`](Paper/PeriodMinimum.lean#L45) · [`WilliamsSSE.Paper.PeriodEstimate.leastCut`](Paper/PeriodMinimum.lean#L70)  
[`WilliamsSSE.Paper.PeriodEstimate.mixed`](Paper/PeriodExample.lean#L10)  

<a id="claim-2-cycles"></a>

### Section 2, cyclic records · One homeomorphism for every period of a decorated word

[TeX line 788](pdf/sse-decidability-identification.tex#L788) · [Lean statements](Statements.lean#L320) · **Direct**

Each record contains the starting vertex and the parallel edge label at each residue. Repetition identifies these records with all fixed points of the corresponding power of the shift. Trivial rotational stabilizer characterizes the least period. The same labels and code induce every finite table and its restriction to exact periods.

**Theorems**  
[`WilliamsSSE.Paper.Conjugacy.periodic_turn`](Paper/BilateralSignal.lean#L58) · [`WilliamsSSE.Paper.Conjugacy.full_iff_least`](Paper/BilateralLeast.lean#L17) · [`WilliamsSSE.Paper.Conjugacy.exact_rotation`](Paper/BilateralLeast.lean#L39) · [`WilliamsSSE.Paper.Conjugacy.pivot_periodic`](Paper/BilateralPivot.lean#L47) · [`WilliamsSSE.Paper.Conjugacy.ActsOnCycles.compose`](Paper/BilateralMotion.lean#L22)  
[`WilliamsSSE.Paper.Conjugacy.ActsOnCycles.inverse`](Paper/BilateralMotion.lean#L29) · [`WilliamsSSE.Paper.Conjugacy.raw_action`](Paper/BilateralMotion.lean#L36) · [`WilliamsSSE.Paper.Conjugacy.delayed_action`](Paper/BilateralClock.lean#L27) · [`WilliamsSSE.Paper.Conjugacy.decorated_realization`](Paper/BilateralRealization.lean#L28)  

**Definitions and data**  
[`WilliamsSSE.Paper.Conjugacy.observed`](Paper/BilateralSignal.lean#L15) · [`WilliamsSSE.Paper.Conjugacy.periodicPath`](Paper/BilateralSignal.lean#L40) · [`WilliamsSSE.Paper.Conjugacy.periodicEquiv`](Paper/BilateralPeriod.lean#L29) · [`WilliamsSSE.Paper.Conjugacy.LeastPeriod`](Paper/BilateralLeast.lean#L14) · [`WilliamsSSE.Paper.Conjugacy.exactEquiv`](Paper/BilateralLeast.lean#L31)  
[`WilliamsSSE.Paper.Conjugacy.labelling`](Paper/BilateralLabelling.lean#L25) · [`WilliamsSSE.Paper.Conjugacy.pivotCode`](Paper/BilateralPivot.lean#L29) · [`WilliamsSSE.Paper.Conjugacy.ActsOnCycles`](Paper/BilateralMotion.lean#L18) · [`WilliamsSSE.Paper.Conjugacy.RealizesCycles`](Paper/BilateralRealization.lean#L18)  

<a id="claim-2-1"></a>

### Lemma 2.1 · Routing a weighted edge

[PDF p. 12](pdf/sse-decidability-identification.pdf#page=12) · [TeX line 858](pdf/sse-decidability-identification.tex#L858) · [Lean statements](Statements.lean#L340) · **Direct**

A selected coefficient represents an edge occurrence. A route gives the shear on marked columns and the identity on the transpose. The decorated version records colors at the marks through short untouched paths.

**Theorems**  
[`Williams.Subdivision.code_route`](Solutions/Sol_WilliamsSSE_direct.lean#L37965) · [`Williams.Action.code_action`](Solutions/Sol_WilliamsSSE_direct.lean#L43379) · [`Williams.Action.move_single`](Solutions/Sol_WilliamsSSE_direct.lean#L43366) · [`WilliamsSSE.Paper.Decoration.route_action`](Paper/AlignedRoutes.lean#L90) · [`WilliamsSSE.Paper.Decoration.code_action`](Paper/AlignedRoutes.lean#L112)  

**Definitions and data**  
[`WilliamsSSE.Paper.Decoration.ProtectedRoute`](Paper/AlignedRoutes.lean#L65)  

<a id="claim-2-chart"></a>

### Section 2, finite cuts and eventual boundary values · Realization of finite charts from their boundary recurrences

[TeX line 905](pdf/sse-decidability-identification.tex#L905) · [Lean statements](Statements.lean#L348) · **Direct**

The formal power series have integer coefficients. The three recurrences past two independent cut indices characterize the data realized by finite rectangular blocks. Recovery preserves the complete sequence of returns and both eventual boundary sequences. The formal list index is the positive degree minus one.

**Theorems**  
[`WilliamsSSE.Paper.Cuts.FiniteChart.reflect`](Paper/ChartProduct.lean#L21) · [`WilliamsSSE.Paper.Cuts.FiniteChart.enter_next`](Paper/ChartProduct.lean#L41) · [`WilliamsSSE.Paper.Cuts.FiniteChart.leave_next`](Paper/ChartProduct.lean#L52) · [`WilliamsSSE.Paper.Cuts.FiniteChart.leave_power`](Paper/ChartTail.lean#L15) · [`WilliamsSSE.Paper.Cuts.FiniteChart.factor`](Paper/ChartTail.lean#L22)  
[`WilliamsSSE.Paper.Cuts.FiniteChart.tails`](Paper/ChartTail.lean#L36) · [`WilliamsSSE.Paper.Cuts.FiniteChart.finite`](Paper/ChartTail.lean#L49) · [`WilliamsSSE.Paper.Cuts.FiniteChart.timed`](Paper/ChartBoundary.lean#L14) · [`WilliamsSSE.Paper.Cuts.FiniteChart.conv_single`](Paper/ChartBoundary.lean#L17) · [`WilliamsSSE.Paper.Cuts.FiniteChart.single_leave`](Paper/ChartBoundary.lean#L25)  
[`WilliamsSSE.Paper.Cuts.FiniteChart.recover_enter`](Paper/ChartBoundary.lean#L39) · [`WilliamsSSE.Paper.Cuts.FiniteChart.recover_leave`](Paper/ChartBoundary.lean#L47) · [`WilliamsSSE.Paper.Cuts.FiniteChart.recover_return`](Paper/ChartRecovery.lean#L14) · [`WilliamsSSE.Paper.Cuts.FiniteChart.recover_all`](Paper/ChartRecovery.lean#L33) · [`WilliamsSSE.Paper.Cuts.FiniteChart.cut_series_inputs`](Paper/ChartRecovery.lean#L42)  
[`WilliamsSSE.Paper.Cuts.FiniteChart.series_coeff`](Paper/ChartSeries.lean#L19) · [`WilliamsSSE.Paper.Cuts.FiniteChart.delayed_coeff`](Paper/ChartSeries.lean#L23) · [`WilliamsSSE.Paper.Cuts.FiniteChart.delayed_zero`](Paper/ChartSeries.lean#L27) · [`WilliamsSSE.Paper.Cuts.FiniteChart.polynomial`](Paper/ChartSeries.lean#L31) · [`WilliamsSSE.Paper.Cuts.FiniteChart.series_shift`](Paper/ChartSeries.lean#L43)  
[`WilliamsSSE.Paper.Cuts.FiniteChart.series_add`](Paper/ChartSeries.lean#L53) · [`WilliamsSSE.Paper.Cuts.FiniteChart.series_conv`](Paper/ChartSeries.lean#L61) · [`WilliamsSSE.Paper.Cuts.FiniteChart.constant_product`](Paper/ChartInverse.lean#L22) · [`WilliamsSSE.Paper.Cuts.FiniteChart.series_equation`](Paper/ChartInverse.lean#L29) · [`WilliamsSSE.Paper.Cuts.FiniteChart.inverse`](Paper/ChartInverse.lean#L45)  
[`WilliamsSSE.Paper.Cuts.FiniteChart.entrance_series`](Paper/ChartExpansion.lean#L16) · [`WilliamsSSE.Paper.Cuts.FiniteChart.exit_series`](Paper/ChartExpansion.lean#L20) · [`WilliamsSSE.Paper.Cuts.FiniteChart.return_series`](Paper/ChartExpansion.lean#L24) · [`WilliamsSSE.Paper.Cuts.FiniteChart.cut_exact`](Paper/ChartExpansion.lean#L33) · [`WilliamsSSE.Paper.Cuts.FiniteChart.transfer`](Paper/ChartFinite.lean#L18)  
[`WilliamsSSE.Paper.Cuts.FiniteChart.existence_iff`](Paper/ChartFinite.lean#L36)  

**Definitions and data**  
[`WilliamsSSE.Paper.Cuts.FiniteChart.conv`](Paper/ChartProduct.lean#L14) · [`WilliamsSSE.Paper.Cuts.FiniteChart.shift`](Paper/ChartProduct.lean#L17) · [`WilliamsSSE.Paper.Cuts.FiniteChart.enter`](Paper/ChartProduct.lean#L28) · [`WilliamsSSE.Paper.Cuts.FiniteChart.leave`](Paper/ChartProduct.lean#L31) · [`WilliamsSSE.Paper.Cuts.FiniteChart.expand`](Paper/ChartProduct.lean#L34)  
[`WilliamsSSE.Paper.Cuts.FiniteChart.atTime`](Paper/ChartBoundary.lean#L12) · [`WilliamsSSE.Paper.Cuts.FiniteChart.recover`](Paper/ChartBoundary.lean#L36) · [`WilliamsSSE.Paper.Cuts.FiniteChart.series`](Paper/ChartSeries.lean#L13) · [`WilliamsSSE.Paper.Cuts.FiniteChart.delayed`](Paper/ChartSeries.lean#L16) · [`WilliamsSSE.Paper.Cuts.FiniteChart.internalStep`](Paper/ChartInverse.lean#L13)  
[`WilliamsSSE.Paper.Cuts.FiniteChart.resolvent`](Paper/ChartInverse.lean#L18) · [`WilliamsSSE.Paper.Cuts.FiniteChart.Agrees`](Paper/ChartFinite.lean#L14)  

<a id="claim-2-2"></a>

### Lemma 2.2 · Realization at a finite cut

[PDF p. 13](pdf/sse-decidability-identification.pdf#page=13) · [TeX line 962](pdf/sse-decidability-identification.tex#L962) · [Lean statements](Statements.lean#L393) · **Direct**

A chart has separate entrance and exit lists for an arbitrary finite internal graph. Index n represents degree n + 1. The tail and coefficient equations imply realization at every large cut, with the product of the left factors on marked columns. Taking the tracking level to be zero removes the short-path restriction.

**Theorems**  
[`WilliamsSSE.Paper.Cuts.negative`](Paper/CutFour.lean#L18) · [`WilliamsSSE.Paper.Cuts.column`](Paper/CutFour.lean#L32) · [`WilliamsSSE.Paper.Cuts.column_neg`](Paper/CutFour.lean#L40) · [`WilliamsSSE.Paper.Cuts.later`](Paper/CutExtra.lean#L55) · [`WilliamsSSE.Paper.Cuts.realize`](Paper/CutSequence.lean#L29)  
[`WilliamsSSE.Paper.Cuts.on_marks`](Paper/CutSequence.lean#L42) · [`WilliamsSSE.Paper.Cuts.equivalent`](Paper/CutSequence.lean#L47)  

**Definitions and data**  
[`WilliamsSSE.Paper.Cuts.Tails`](Paper/CutTails.lean#L18) · [`WilliamsSSE.Paper.Cuts.Plus`](Paper/CutDebit.lean#L19) · [`WilliamsSSE.Paper.Cuts.Minus`](Paper/CutSigns.lean#L18)  

<a id="section-3"></a>

## 3. The finite relative character

<a id="claim-3-input"></a>

### Section 3.1, algebraic inputs · Stable lifts and the image of polynomial central words

[TeX line 1004](pdf/sse-decidability-identification.tex#L1004) · [Lean statements](Statements.lean#L405) · **Direct**

The calculations use only the stated images in each truncated ring. The proof of the order and the image uses the one-layer kernel and independent rotations. General results about other rings are background references.

**Theorems**  
[`WilliamsSSE.Elementary.based`](Solutions/Sol_WilliamsSSE_direct.lean#L66142) · [`WilliamsSSE.Paper.IntegralReduction.polynomial`](Paper/IntegralStable.lean#L32) · [`WilliamsSSE.Paper.Layers.constants`](Paper/Rotations.lean#L67) · [`WilliamsSSE.Paper.Layers.full_image`](Paper/Rotations.lean#L81) · [`WilliamsSSE.Paper.Layers.exact_size`](Paper/Layers.lean#L128)  
[`Williams.Layer.one_layer`](Solutions/Sol_WilliamsSSE_direct.lean#L69487) · [`WilliamsSSE.Paper.Cycles.normal_form`](Paper/CyclicExpansion.lean#L34)  

<a id="claim-3-laws"></a>

### Section 3.1, symbol laws · The three Dennis–Stein laws

[TeX line 1072](pdf/sse-decidability-identification.tex#L1072) · [Lean statements](Statements.lean#L414) · **Direct**

The argument r in ds is the inverse of 1 − ab. The addition law uses b + c(1 − ab). The product law holds before passing to the truncated ring. The last theorem states the monomial formula with positive second exponent k + 1.

**Theorems**  
[`WilliamsSSE.Paper.Symbols.ds_project`](Paper/SymbolInterchange.lean#L15) · [`WilliamsSSE.Paper.Symbols.central`](Paper/SymbolInterchange.lean#L20) · [`WilliamsSSE.Paper.Symbols.interchange`](Paper/SymbolInterchange.lean#L23) · [`WilliamsSSE.Paper.Symbols.skew`](Paper/SymbolSkew.lean#L47) · [`WilliamsSSE.Paper.Symbols.second`](Paper/SymbolSum.lean#L33)  
[`WilliamsSSE.Paper.Symbols.first`](Paper/SymbolSkew.lean#L59) · [`WilliamsSSE.Paper.TriangleSymbol.any_pair`](Paper/TriangleAny.lean#L22) · [`WilliamsSSE.Paper.TriangleSymbol.product`](Paper/TriangleFinish.lean#L48) · [`WilliamsSSE.Paper.Symbols.ds_one`](Paper/SymbolOne.lean#L14) · [`WilliamsSSE.Paper.Residues.digit_plus`](Paper/ResidueAddition.lean#L36)  
[`WilliamsSSE.Paper.Residues.digit_product`](Paper/SymbolProduct.lean#L14) · [`WilliamsSSE.Paper.Residues.digit_power`](Paper/SymbolProduct.lean#L24) · [`WilliamsSSE.Paper.Cycles.high_symbol`](Paper/CyclicMonomial.lean#L14)  

**Definitions and data**  
[`WilliamsSSE.Paper.Symbols.ds`](Paper/Symbols.lean#L22) · [`WilliamsSSE.Paper.Symbols.plus`](Paper/SymbolSum.lean#L23)  

<a id="claim-3-1"></a>

### Lemma 3.1 · Cyclic decomposition and functorial truncation

[PDF p. 16](pdf/sse-decidability-identification.pdf#page=16) · [TeX line 1165](pdf/sse-decidability-identification.tex#L1165) · [Lean statements](Statements.lean#L431) · **Direct**

The coordinate of index i has order i + 1, including a trivial first slot. The inverse rotation is the Dennis–Stein generator. Reduction is proved on all elements of the relative kernel.

**Theorems**  
[`WilliamsSSE.Paper.Layers.symbol_basis`](Paper/Comparison.lean#L29) · [`WilliamsSSE.Paper.Layers.truncate`](Paper/Coordinates.lean#L113) · [`WilliamsSSE.Paper.Layers.exact_size`](Paper/Layers.lean#L128) · [`WilliamsSSE.Paper.Layers.encode_rotation`](Paper/Coordinates.lean#L60) · [`WilliamsSSE.Paper.Cycles.in_symbols`](Paper/CycleSlots.lean#L17)  
[`WilliamsSSE.Paper.Cycles.weight_sign`](Paper/CyclicExpansion.lean#L17) · [`WilliamsSSE.Paper.Cycles.normal_form`](Paper/CyclicExpansion.lean#L34) · [`WilliamsSSE.Paper.Cycles.symbol_order`](Paper/CyclicExpansion.lean#L44) · [`WilliamsSSE.Paper.Cycles.project_generator`](Paper/CyclicExpansion.lean#L50) · [`WilliamsSSE.Paper.Cycles.high_symbol`](Paper/CyclicMonomial.lean#L14)  

**Definitions and data**  
[`WilliamsSSE.Paper.Layers.coordinates`](Paper/Coordinates.lean#L99) · [`WilliamsSSE.Paper.Cycles.weighted`](Paper/CyclicExpansion.lean#L14)  

<a id="claim-3-coding"></a>

### Section 3.1, coding · Polynomial and word codes

[TeX line 1194](pdf/sse-decidability-identification.tex#L1194) · [Lean statements](Statements.lean#L445) · **Direct**

Positive and negative multiplicities encode an arbitrary integer polynomial. Equality at level j tests the first j signed counts. A code can represent every word. Taking the inverse of the constant word is implemented by reversing and negating its roots.

**Theorems**  
[`WilliamsSSE.Paper.CentralWord.represent`](Paper/CollectCoefficient.lean#L24) · [`WilliamsSSE.Paper.CentralWord.onto`](Paper/CollectCoefficient.lean#L34) · [`WilliamsSSE.Paper.CentralWord.value_eq`](Paper/CollectCoefficient.lean#L60) · [`WilliamsSSE.Paper.CentralWord.cross_prim`](Paper/CollectEffective.lean#L20) · [`WilliamsSSE.Paper.CentralWord.tally_prim`](Paper/CollectEffective.lean#L42)  
[`WilliamsSSE.Paper.CentralWord.same_prim`](Paper/CollectEffective.lean#L48) · [`WilliamsSSE.Paper.CentralWord.run_onto`](Paper/CollectSymbol.lean#L11) · [`WilliamsSSE.Paper.CentralWord.run_star`](Paper/CollectWords.lean#L41) · [`WilliamsSSE.Paper.CentralWord.run_atZero`](Paper/CollectWords.lean#L69) · [`WilliamsSSE.Paper.CentralWord.run_relative`](Paper/CollectWords.lean#L78)  
[`WilliamsSSE.Paper.CentralWord.valid_relative`](Paper/CollectWords.lean#L82) · [`WilliamsSSE.Paper.CentralWord.relative_prim`](Paper/CollectCode.lean#L30)  

**Definitions and data**  
[`WilliamsSSE.Paper.CentralWord.Terms`](Paper/CollectPolynomial.lean#L12) · [`WilliamsSSE.Paper.CentralWord.value`](Paper/CollectPolynomial.lean#L27) · [`WilliamsSSE.Paper.CentralWord.times`](Paper/CollectPolynomial.lean#L17) · [`WilliamsSSE.Paper.CentralWord.run`](Paper/CollectWords.lean#L14)  

<a id="claim-3-projection"></a>

### Section 3.1, projection · Testing the elementary projection

[TeX line 1202](pdf/sse-decidability-identification.tex#L1202) · [Lean statements](Statements.lean#L463) · **Direct**

The first b basis vectors suffice even though the projected action is on infinite vectors. Both directions and primitive recursiveness on arbitrary input words are included.

**Theorems**  
[`WilliamsSSE.Paper.CentralWord.away`](Paper/CollectAction.lean#L38) · [`WilliamsSSE.Paper.CentralWord.linear`](Paper/CollectAction.lean#L51) · [`WilliamsSSE.Paper.CentralWord.fixes_iff`](Paper/CollectAction.lean#L69) · [`WilliamsSSE.Paper.CentralWord.action_length`](Paper/CollectEvaluation.lean#L30) · [`WilliamsSSE.Paper.CentralWord.evaluate`](Paper/CollectEvaluation.lean#L37)  
[`WilliamsSSE.Paper.CentralWord.central_iff`](Paper/CollectEvaluation.lean#L76) · [`WilliamsSSE.Paper.CentralWord.central_prim`](Paper/CollectCentral.lean#L36)  

**Definitions and data**  
[`WilliamsSSE.Paper.CentralWord.extent`](Paper/CollectAction.lean#L12) · [`WilliamsSSE.Paper.CentralWord.central`](Paper/CollectEvaluation.lean#L72)  

<a id="claim-3-derivation"></a>

### Section 3.1, derivation · Enumeration of word equalities

[TeX line 1213](pdf/sse-decidability-identification.tex#L1213) · [Lean statements](Statements.lean#L474) · **Direct**

An enumerated equality holds in the group. In the reverse direction the monoid modulo enumerated equalities admits an action of the presentation through its units. Applying this map to a true equality gives a finite stage witnessing it.

**Theorems**  
[`WilliamsSSE.Paper.CentralWord.true_inputs`](Paper/CollectRelations.lean#L42) · [`WilliamsSSE.Paper.CentralWord.true_stage`](Paper/CollectBucket.lean#L46) · [`WilliamsSSE.Paper.CentralWord.Derived.sound`](Paper/CollectBucket.lean#L60) · [`WilliamsSSE.Paper.CentralWord.from_inputs`](Paper/CollectBucket.lean#L64) · [`WilliamsSSE.Paper.CentralWord.Derived.product`](Paper/CollectDerivations.lean#L20)  
[`WilliamsSSE.Paper.CentralWord.mark_eq`](Paper/CollectQuotient.lean#L18) · [`WilliamsSSE.Paper.CentralWord.descend_word`](Paper/CollectEquality.lean#L45) · [`WilliamsSSE.Paper.CentralWord.derives_iff`](Paper/CollectEquality.lean#L53) · [`WilliamsSSE.Paper.CentralWord.initial_prim`](Paper/CollectGenerate.lean#L43) · [`WilliamsSSE.Paper.CentralWord.advance_prim`](Paper/CollectSearch.lean#L27)  
[`WilliamsSSE.Paper.CentralWord.stage_prim`](Paper/CollectSearch.lean#L33) · [`WilliamsSSE.Paper.CentralWord.membership_prim`](Paper/CollectSearch.lean#L45)  

**Definitions and data**  
[`WilliamsSSE.Paper.CentralWord.inputs`](Paper/CollectRelations.lean#L19) · [`WilliamsSSE.Paper.CentralWord.stage`](Paper/CollectBucket.lean#L18) · [`WilliamsSSE.Paper.CentralWord.Derived`](Paper/CollectBucket.lean#L22) · [`WilliamsSSE.Paper.CentralWord.wordMonoid`](Paper/CollectQuotient.lean#L26) · [`WilliamsSSE.Paper.CentralWord.roots`](Paper/CollectEquality.lean#L17)  

<a id="claim-3-central"></a>

### Section 3.1, central · Computation of the tuple

[TeX line 1227](pdf/sse-decidability-identification.tex#L1227) · [Lean statements](Statements.lean#L493) · **Direct**

The search enumerates digit lists and stage numbers. A candidate list is normalized to one entry modulo each d, with an out-of-range entry replaced by zero. The returned tuple is unique. The input must have positive truncation and identity elementary projection, and the function is total even if these fail.

**Theorems**  
[`WilliamsSSE.Paper.CentralWord.symbol_value`](Paper/CollectSymbol.lean#L52) · [`WilliamsSSE.Paper.CentralWord.slot_value`](Paper/CollectSymbol.lean#L61) · [`WilliamsSSE.Paper.CentralWord.vector_digits`](Paper/CollectDigits.lean#L26) · [`WilliamsSSE.Paper.CentralWord.digits_vector`](Paper/CollectDigits.lean#L36) · [`WilliamsSSE.Paper.CentralWord.copies_value`](Paper/CollectDigits.lean#L51)  
[`WilliamsSSE.Paper.CentralWord.form_value`](Paper/CollectDigits.lean#L64) · [`WilliamsSSE.Paper.CentralWord.rep_value`](Paper/CollectDigits.lean#L79) · [`WilliamsSSE.Paper.CentralWord.rep_prim`](Paper/CollectRepresent.lean#L72) · [`WilliamsSSE.Paper.CentralWord.good_iff`](Paper/CollectHalt.lean#L26) · [`WilliamsSSE.Paper.CentralWord.halts`](Paper/CollectHalt.lean#L30)  
[`WilliamsSSE.Paper.CentralWord.selected`](Paper/CollectHalt.lean#L50) · [`WilliamsSSE.Paper.CentralWord.index_computable`](Paper/CollectAlgorithm.lean#L27) · [`WilliamsSSE.Paper.CentralWord.solver_computable`](Paper/CollectAlgorithm.lean#L35) · [`WilliamsSSE.Paper.CentralWord.rejects`](Paper/CollectResult.lean#L9) · [`WilliamsSSE.Paper.CentralWord.computes`](Paper/CollectResult.lean#L20)  
[`WilliamsSSE.Paper.CentralWord.calculation`](Paper/CollectResult.lean#L38)  

<a id="claim-3-torus"></a>

### Section 3.2, unit factors · Ordered unit factors and the auxiliary coordinate

[TeX line 1239](pdf/sse-decidability-identification.tex#L1239) · [Lean statements](Statements.lean#L511) · **Direct**

The commutator on ordinary indices sharing a final auxiliary index gives one symbol. Using the same pair of indices twice gives its square. The formula through the auxiliary index and the three bounds for the opposite-root interchange are proved in TriangleAuxiliary.

**Theorems**  
[`WilliamsSSE.Paper.TriangleSymbol.common_first`](Paper/TriangleUnit.lean#L57) · [`WilliamsSSE.Paper.TriangleSymbol.as_bracket`](Paper/TriangleUnit.lean#L40) · [`WilliamsSSE.Paper.TriangleSymbol.multiply`](Paper/TriangleBrace.lean#L42) · [`WilliamsSSE.Paper.TriangleSymbol.left_mul`](Paper/TriangleBilinear.lean#L23) · [`WilliamsSSE.Paper.TriangleSymbol.right_mul`](Paper/TriangleBilinear.lean#L13)  
[`WilliamsSSE.Paper.TriangleSymbol.skew`](Paper/TriangleBrace.lean#L13) · [`WilliamsSSE.Paper.TriangleSymbol.negative`](Paper/TriangleNegative.lean#L13) · [`WilliamsSSE.Paper.TriangleSymbol.common_last`](Paper/TriangleCommon.lean#L30) · [`WilliamsSSE.Paper.TriangleSymbol.same_index`](Paper/TriangleBilinear.lean#L34) · [`WilliamsSSE.Paper.TriangleSymbol.split`](Paper/TriangleSplit.lean#L28)  
[`WilliamsSSE.Paper.TriangleSymbol.any_pair`](Paper/TriangleAny.lean#L22) · [`WilliamsSSE.Paper.TriangleSymbol.spare`](Paper/TriangleSplit.lean#L13) · [`WilliamsSSE.Paper.TriangleSymbol.auxiliary_index`](Paper/TriangleAuxiliary.lean#L13) · [`WilliamsSSE.Paper.TriangleSymbol.opposite`](Paper/TriangleAuxiliary.lean#L22) · [`WilliamsSSE.Paper.TriangleSymbol.corrections`](Paper/TriangleAuxiliary.lean#L33)  

**Definitions and data**  
[`WilliamsSSE.Paper.TriangleSymbol.tor`](Paper/TriangleAny.lean#L33) · [`WilliamsSSE.Paper.TriangleSymbol.brace`](Paper/TriangleUnit.lean#L52)  

<a id="claim-3-2"></a>

### Lemma 3.2 · Transfer with the unstripped comparison

[PDF p. 19](pdf/sse-decidability-identification.pdf#page=19) · [TeX line 1380](pdf/sse-decidability-identification.tex#L1380) · [Lean statements](Statements.lean#L530) · **Direct**

Any commutative rings and any homomorphism are allowed. Displaying a stable word already implies determinant one. The new lift gives equality in the Steinberg group before taking a quotient.

**Theorems**  
[`WilliamsSSE.Paper.Transfer.change_ring`](Paper/TransferSpares.lean#L66) · [`WilliamsSSE.Paper.Transfer.transfer`](Paper/TransferExact.lean#L17)  

<a id="claim-3-3"></a>

### Lemma 3.3 · Dependence on the map, composition, transport and sums

[PDF p. 20](pdf/sse-decidability-identification.pdf#page=20) · [TeX line 1425](pdf/sse-decidability-identification.tex#L1425) · [Lean statements](Statements.lean#L534) · **Direct**

Equality on the cokernel means that every column of the difference belongs to the target image. The determinant is nonzero and the off-block actions of the normalizers agree. The other links give composition, change of a common lift, conjugation and the product for disjoint blocks. The map is an actual linear equivalence on polynomial cokernels. The column criterion is an equivalence. For every realized map the relative kernel contains a unique value for all representing pairs. A common lift can be changed with the same action outside the main block, which includes the specified determinant coordinate.

**Theorems**  
[`WilliamsSSE.Paper.Boundary.invariant`](Paper/BoundaryInvariant.lean#L20) · [`WilliamsSSE.Detection.constant`](Solutions/Sol_WilliamsSSE_direct.lean#L71792) · [`Williams.Congruence.Character.compose`](Solutions/Sol_WilliamsSSE_direct.lean#L54388) · [`Williams.Congruence.Character.change_common`](Solutions/Sol_WilliamsSSE_direct.lean#L54401) · [`Williams.Congruence.Character.conjugate`](Solutions/Sol_WilliamsSSE_direct.lean#L54424)  
[`Williams.Congruence.Character.add`](Solutions/Sol_WilliamsSSE_direct.lean#L54588) · [`Williams.Congruence.Character.disjoint`](Solutions/Sol_WilliamsSSE_direct.lean#L54561) · [`Williams.Congruence.Character.kernel`](Solutions/Sol_WilliamsSSE_direct.lean#L54354) · [`Williams.Congruence.Character.identity`](Solutions/Sol_WilliamsSSE_direct.lean#L54413) · [`Williams.Congruence.Character.inverse`](Solutions/Sol_WilliamsSSE_direct.lean#L54417)  
[`Williams.Congruence.Character.move_display`](Solutions/Sol_WilliamsSSE_direct.lean#L54489) · [`Williams.Congruence.Character.disjoint_move`](Solutions/Sol_WilliamsSSE_direct.lean#L54537) · [`Williams.Congruence.Character.left_extra`](Solutions/Sol_WilliamsSSE_direct.lean#L54570) · [`Williams.Congruence.Character.right_extra`](Solutions/Sol_WilliamsSSE_direct.lean#L54576) · [`Williams.Congruence.Character.combine`](Solutions/Sol_WilliamsSSE_direct.lean#L54599)  
[`Williams.Congruence.Character.relabel`](Solutions/Sol_WilliamsSSE_direct.lean#L54635) · [`Williams.Congruence.Character.swap_block`](Solutions/Sol_WilliamsSSE_direct.lean#L54684) · [`Williams.Congruence.Character.switch_names`](Solutions/Sol_WilliamsSSE_direct.lean#L54708) · [`Williams.Congruence.Character.move_central`](Solutions/Sol_WilliamsSSE_direct.lean#L54773) · [`Williams.Congruence.Character.reindex`](Solutions/Sol_WilliamsSSE_direct.lean#L54791)  
[`WilliamsSSE.Paper.PresentationArrow.Arrow.det_left`](Paper/ArrowPair.lean#L27) · [`WilliamsSSE.Paper.PresentationArrow.Arrow.det_right`](Paper/ArrowPair.lean#L30) · [`WilliamsSSE.Paper.PresentationArrow.Arrow.descent`](Paper/ArrowCokernel.lean#L28) · [`WilliamsSSE.Paper.PresentationArrow.Arrow.generator`](Paper/ArrowGenerators.lean#L17) · [`WilliamsSSE.Paper.PresentationArrow.Arrow.iff_columns`](Paper/ArrowGenerators.lean#L40)  
[`WilliamsSSE.Paper.PresentationArrow.Arrow.central`](Paper/ArrowCharge.lean#L31) · [`WilliamsSSE.Paper.PresentationArrow.Arrow.invariant`](Paper/ArrowCharge.lean#L39) · [`WilliamsSSE.Paper.PresentationArrow.Arrow.additive`](Paper/ArrowLaws.lean#L18) · [`WilliamsSSE.Paper.PresentationArrow.Arrow.common`](Paper/ArrowLaws.lean#L25) · [`WilliamsSSE.Paper.PresentationArrow.Arrow.transport`](Paper/ArrowLaws.lean#L36)  
[`WilliamsSSE.Paper.PresentationArrow.Arrow.direct`](Paper/ArrowSum.lean#L33) · [`WilliamsSSE.Paper.PresentationArrow.Frame.Matches.same`](Paper/ArrowRebase.lean#L17) · [`WilliamsSSE.Paper.PresentationArrow.Arrow.independent`](Paper/ArrowRebase.lean#L36) · [`WilliamsSSE.Paper.PresentationArrow.Arrow.comp_iso`](Paper/ArrowUnique.lean#L17) · [`WilliamsSSE.Paper.PresentationArrow.Arrow.back_iso`](Paper/ArrowUnique.lean#L20)  
[`WilliamsSSE.Paper.PresentationArrow.Arrow.unique`](Paper/ArrowUnique.lean#L26) · [`WilliamsSSE.Paper.PresentationArrow.Arrow.at_identity`](Paper/ArrowUnique.lean#L33)  

**Definitions and data**  
[`WilliamsSSE.Paper.PresentationArrow.Arrow`](Paper/ArrowPair.lean#L16) · [`WilliamsSSE.Paper.PresentationArrow.Arrow.comp`](Paper/ArrowPair.lean#L33) · [`WilliamsSSE.Paper.PresentationArrow.Arrow.back`](Paper/ArrowPair.lean#L43) · [`WilliamsSSE.Paper.PresentationArrow.Arrow.descend`](Paper/ArrowCokernel.lean#L17) · [`WilliamsSSE.Paper.PresentationArrow.Arrow.iso`](Paper/ArrowCokernel.lean#L51)  
[`WilliamsSSE.Paper.PresentationArrow.Frame`](Paper/ArrowCharge.lean#L15) · [`WilliamsSSE.Paper.PresentationArrow.Frame.Matches`](Paper/ArrowCharge.lean#L19) · [`WilliamsSSE.Paper.PresentationArrow.Arrow.charge`](Paper/ArrowCharge.lean#L35) · [`WilliamsSSE.Paper.PresentationArrow.Arrow.sum`](Paper/ArrowSum.lean#L18) · [`WilliamsSSE.Paper.PresentationArrow.Arrow.together`](Paper/ArrowSum.lean#L28)  
[`WilliamsSSE.Paper.PresentationArrow.Frame.rebase`](Paper/ArrowRebase.lean#L26)  

<a id="claim-3-integral"></a>

### Section 3.3, elementary words · From integer elimination to a stable polynomial word

[TeX line 1477](pdf/sse-decidability-identification.tex#L1477) · [Lean statements](Statements.lean#L584) · **Direct**

Integer row additions are inverted before lifting the resulting word into the polynomial ring. The degree reduction applies to a matrix whose constant term is the identity. Transfer handles the original constant term, including the empty matrix.

**Theorems**  
[`WilliamsSSE.Paper.IntegralReduction.Step.add`](Paper/IntegralColumns.lean#L29) · [`WilliamsSSE.Paper.IntegralReduction.Step.primitive`](Paper/IntegralColumns.lean#L56) · [`WilliamsSSE.Paper.IntegralReduction.least`](Paper/IntegralPivot.lean#L13) · [`WilliamsSSE.Paper.IntegralReduction.unit_entry`](Paper/IntegralPivot.lean#L35) · [`WilliamsSSE.Paper.IntegralReduction.Step.place`](Paper/IntegralPivot.lean#L51)  
[`WilliamsSSE.Paper.IntegralReduction.Step.last`](Paper/IntegralPivot.lean#L59) · [`WilliamsSSE.Paper.IntegralReduction.diagonal_entry`](Paper/IntegralPivot.lean#L70) · [`WilliamsSSE.Paper.IntegralReduction.Step.clear`](Paper/IntegralClear.lean#L11) · [`WilliamsSSE.Paper.IntegralReduction.finish`](Paper/IntegralClear.lean#L32) · [`WilliamsSSE.Paper.IntegralReduction.remaining`](Paper/IntegralClear.lean#L47)  
[`WilliamsSSE.Paper.IntegralReduction.integer`](Paper/IntegralClear.lean#L60) · [`WilliamsSSE.Paper.IntegralReduction.constant`](Paper/IntegralStable.lean#L13) · [`WilliamsSSE.Elementary.higman`](Solutions/Sol_WilliamsSSE_direct.lean#L65944) · [`WilliamsSSE.Elementary.nilpotent`](Solutions/Sol_WilliamsSSE_direct.lean#L65984) · [`WilliamsSSE.Elementary.turn_stable`](Solutions/Sol_WilliamsSSE_direct.lean#L66019)  
[`WilliamsSSE.Elementary.reduction`](Solutions/Sol_WilliamsSSE_direct.lean#L66105) · [`WilliamsSSE.Elementary.based`](Solutions/Sol_WilliamsSSE_direct.lean#L66142) · [`WilliamsSSE.Elementary.transfer`](Solutions/Sol_WilliamsSSE_direct.lean#L66171) · [`WilliamsSSE.Paper.IntegralReduction.polynomial`](Paper/IntegralStable.lean#L32)  

**Definitions and data**  
[`WilliamsSSE.Paper.IntegralReduction.Fixed`](Paper/IntegralColumns.lean#L12) · [`WilliamsSSE.Paper.IntegralReduction.Step`](Paper/IntegralColumns.lean#L16)  

<a id="claim-3-4"></a>

### Lemma 3.4 · Paired words over a general fibre square

[PDF p. 21](pdf/sse-decidability-identification.pdf#page=21) · [TeX line 1544](pdf/sse-decidability-identification.tex#L1544) · [Lean statements](Statements.lean#L607) · **Direct**

For a surjective map and a Noetherian source of dimension at most two, the equivalence uses the original order at least four. The right side is equality of the two fixed lifts modulo the image of the full central kernel.

**Theorems**  
[`WilliamsSSE.Paper.Fibre.dbl_dim`](Paper/FibreRing.lean#L39) · [`WilliamsSSE.Paper.Fibre.lift_pair`](Paper/FibreLift.lean#L58) · [`WilliamsSSE.Paper.Fibre.descend`](Paper/FibreTrim.lean#L48) · [`WilliamsSSE.Paper.Fibre.criterion`](Paper/FibreCriterion.lean#L20)  

**Definitions and data**  
[`WilliamsSSE.Paper.Fibre.Parallel`](Paper/FibreWords.lean#L19)  

<a id="claim-3-5"></a>

### Lemma 3.5 · The two-slot boundary and depth reduction

[PDF p. 22](pdf/sse-decidability-identification.pdf#page=22) · [TeX line 1583](pdf/sse-decidability-identification.tex#L1583) · [Lean statements](Statements.lean#L614) · **Direct**

The domain imposes determinant one and identity after reduction. The boundary is independent of the chosen word and multiplicative. Every relative class occurs in order two. At even level, vanishing implies a word in depth-half shears at the same order whenever that order is at least four.

**Theorems**  
[`WilliamsSSE.Paper.Boundary.equal`](Paper/BoundaryInvariant.lean#L33) · [`WilliamsSSE.Paper.Boundary.inverse`](Paper/BoundarySurjection.lean#L44) · [`WilliamsSSE.Paper.Boundary.comparison`](Paper/BoundaryPair.lean#L16) · [`WilliamsSSE.Paper.Boundary.onto`](Paper/BoundarySurjection.lean#L33) · [`WilliamsSSE.Paper.Boundary.depth`](Paper/BoundaryHom.lean#L40)  
[`Williams.Congruence.PolynomialCase.depth`](Solutions/Sol_WilliamsSSE_direct.lean#L53074) · [`Williams.Depth.descent`](Solutions/Sol_WilliamsSSE_direct.lean#L26397)  

**Definitions and data**  
[`WilliamsSSE.Paper.Boundary.domain`](Paper/BoundaryMatrices.lean#L16) · [`WilliamsSSE.Paper.Boundary.boundary`](Paper/BoundaryHom.lean#L28)  

<a id="claim-3-6"></a>

### Lemma 3.6 · Removal of identity coordinates

[PDF p. 23](pdf/sse-decidability-identification.pdf#page=23) · [TeX line 1653](pdf/sse-decidability-identification.tex#L1653) · [Lean statements](Statements.lean#L625) · **Direct**

The ring is commutative Noetherian of dimension at most two. The order after removing one slot is at least four. The elementary word is formed in that order.

**Theorems**  
[`Williams.Stability.short_of_dim`](Solutions/Sol_WilliamsSSE_direct.lean#L26903) · [`Williams.Stability.stability`](Solutions/Sol_WilliamsSSE_direct.lean#L26810) · [`Williams.Stability.remove_one`](Solutions/Sol_WilliamsSSE_direct.lean#L26960)  

<a id="claim-3-7"></a>

### Lemma 3.7 · Rotation and exchange characters

[PDF p. 24](pdf/sse-decidability-identification.pdf#page=24) · [TeX line 1757](pdf/sse-decidability-identification.tex#L1757) · [Lean statements](Statements.lean#L630) · **Direct**

A positive rotation has the inverse symbol. The last rotation generates exactly the kernel and has the stated order. For the exchange, reduction from a larger level and comparison on the pair of cycle modules give the finite dyadic sum, including levels below the orbit length. Both formulas hold for arbitrary compatible lifts at the requested level. Existence is proved on the scalar presentation for a turn and on the doubled presentation with two identity slots for an exchange. Interchanging the two identity slots corrects the determinant.

**Theorems**  
[`WilliamsSSE.Rotation.value`](Solutions/Sol_WilliamsSSE_direct.lean#L70560) · [`WilliamsSSE.Paper.Cycles.in_symbols`](Paper/CycleSlots.lean#L17) · [`WilliamsSSE.Paper.Cycles.tick`](Paper/CycleTurn.lean#L16) · [`WilliamsSSE.Paper.Cycles.kernel`](Paper/CycleTurn.lean#L59) · [`WilliamsSSE.Paper.Cycles.exchange`](Paper/CycleFlip.lean#L29)  
[`WilliamsSSE.Paper.Cycles.exchange_relative`](Paper/CycleFlip.lean#L37) · [`WilliamsSSE.Paper.Cycles.series`](Paper/CycleSlots.lean#L48) · [`WilliamsSSE.Paper.Cycles.late`](Paper/CycleSlots.lean#L25) · [`WilliamsSSE.Paper.Cycles.one`](Paper/CycleSlots.lean#L22) · [`WilliamsSSE.Paper.Cycles.rotation_charge`](Paper/CycleFormula.lean#L15)  
[`WilliamsSSE.Paper.Cycles.top_coordinate`](Paper/CycleFormula.lean#L26) · [`WilliamsSSE.Paper.Cycles.mem_indices`](Paper/CycleFormula.lean#L38) · [`WilliamsSSE.Paper.Cycles.cutoff_sum`](Paper/CycleFormula.lean#L46) · [`WilliamsSSE.Paper.Cycles.exchange_charge`](Paper/CycleFormula.lean#L57) · [`WilliamsSSE.Paper.Cycles.action_at`](Paper/CycleNative.lean#L18)  
[`WilliamsSSE.Paper.Cycles.turn_bijective`](Paper/CycleNative.lean#L37) · [`WilliamsSSE.Paper.Cycles.rotation_at`](Paper/CycleAtLevel.lean#L17) · [`WilliamsSSE.Paper.Cycles.exchange_at`](Paper/CycleAtLevel.lean#L26) · [`WilliamsSSE.Paper.Cycles.padded_model`](Paper/CyclePadding.lean#L28) · [`WilliamsSSE.Paper.Cycles.twice_stable`](Paper/CycleDoubleSwap.lean#L25)  
[`WilliamsSSE.Paper.Cycles.twice_det`](Paper/CycleDoubleSwap.lean#L28) · [`WilliamsSSE.Paper.Cycles.exchange_display`](Paper/CycleDisplay.lean#L22) · [`WilliamsSSE.Paper.Cycles.rotation_display`](Paper/CycleComparisons.lean#L17) · [`WilliamsSSE.Paper.Cycles.both_displays`](Paper/CycleComparisons.lean#L27)  

**Definitions and data**  
[`WilliamsSSE.Paper.Cycles.generator`](Paper/CycleSlots.lean#L15) · [`WilliamsSSE.Paper.Cycles.indices`](Paper/CycleFormula.lean#L35)  

<a id="section-4"></a>

## 4. Restriction to short periodic orbits

<a id="claim-4-1"></a>

### Lemma 4.1 · Order of omitted pivots

[PDF p. 26](pdf/sse-decidability-identification.pdf#page=26) · [TeX line 1867](pdf/sse-decidability-identification.tex#L1867) · [Lean statements](Statements.lean#L658) · **Direct**

Any permutation of the omitted list gives legal eliminations and the same lift, with the specified retained normalizer and spare coordinate.

**Theorems**  
[`WilliamsSSE.Paper.Locality.pivots`](Paper/LocalityPivots.lean#L12) · [`Williams.Restriction.Network.Separated.closed`](Solutions/Sol_WilliamsSSE_direct.lean#L50641) · [`Williams.Restriction.Cut.Closed.reorder`](Solutions/Sol_WilliamsSSE_direct.lean#L48849) · [`Williams.Restriction.Cut.Slide.sweep`](Solutions/Sol_WilliamsSSE_direct.lean#L48874)  

<a id="claim-4-2"></a>

### Lemma 4.2 · Bipartite restriction

[PDF p. 26](pdf/sse-decidability-identification.pdf#page=26) · [TeX line 1911](pdf/sse-decidability-identification.tex#L1911) · [Lean statements](Statements.lean#L664) · **Direct**

The comparison includes the omitted-first sweeps of the two endpoint matrices. The prescribed costs occur in the alternating network. Equality holds for the lifts before passage to relative classes.

**Theorems**  
[`Williams.Restriction.Cut.endpoint`](Solutions/Sol_WilliamsSSE_direct.lean#L49761) · [`Williams.Restriction.lifted_restriction`](Solutions/Sol_WilliamsSSE_direct.lean#L49856) · [`Williams.Restriction.Network.Separated.compare`](Solutions/Sol_WilliamsSSE_direct.lean#L50756)  

<a id="claim-4-3"></a>

### Corollary 4.3 · Aligned restriction

[PDF p. 27](pdf/sse-decidability-identification.pdf#page=27) · [TeX line 1965](pdf/sse-decidability-identification.tex#L1965) · [Lean statements](Statements.lean#L669) · **Direct**

The retained matching is part of the data. The second normalizer uses the signed relabeling of the first. The conclusion is the identity in the ambient group.

**Theorems**  
[`Williams.Restriction.Matched.relative_one`](Solutions/Sol_WilliamsSSE_direct.lean#L50329) · [`Williams.Restriction.aligned_restriction`](Solutions/Sol_WilliamsSSE_direct.lean#L50365) · [`Williams.Restriction.Network.Separated.aligned`](Solutions/Sol_WilliamsSSE_direct.lean#L50707)  

<a id="claim-4-4"></a>

### Lemma 4.4 · Changing the word length and transporting a decorated arrow

[PDF p. 29](pdf/sse-decidability-identification.pdf#page=29) · [TeX line 2093](pdf/sse-decidability-identification.tex#L2093) · [Lean statements](Statements.lean#L674) · **Direct**

The catalogues and both alternating presentations are constructed over arbitrary finite alphabets. Edges distinguish parallel letters. The dummy value used outside a window cannot occur inside a legal word. A unique middle word gives the two overlap products for each move, including the case of an empty alphabet. The comparison applies for every choice of the retained normalizer and separately gives the comparison for each incidence length. The stationary character is unchanged along either transport. The path-level identities apply without a primitivity hypothesis. An explicit map using equality of the periodic subgroups identifies the two quotients. For every positive length a decorated code from the original graph reads the stated block at its actual starting time. Its inverse column map is the initial incidence matrix. Both endpoint lengths can change independently. At shorter lengths the intrinsic formulas still agree. The polynomial normalizer comparison uses the stated lower bound.

**Theorems**  
[`Williams.Restriction.Windows.incidence_comparison`](Solutions/Sol_WilliamsSSE_direct.lean#L51312) · [`Williams.Restriction.Windows.half_comparison`](Solutions/Sol_WilliamsSSE_direct.lean#L51318) · [`WilliamsSSE.Paper.Locality.zero_on_word`](Paper/LocalityWord.lean#L14) · [`WilliamsSSE.Paper.Locality.transport_words`](Paper/LocalityWord.lean#L22) · [`WilliamsSSE.Paper.Obstruction.change`](Paper/ObstructionLaws.lean#L13)  
[`WilliamsSSE.Paper.Obstruction.compose`](Paper/ObstructionLaws.lean#L21) · [`WilliamsSSE.Paper.Windows.catalogue`](Paper/WindowCatalogue.lean#L13) · [`WilliamsSSE.Paper.Windows.keys`](Paper/WindowNames.lean#L15) · [`WilliamsSSE.Paper.Windows.names`](Paper/WindowNames.lean#L44) · [`WilliamsSSE.Paper.Windows.real_letters`](Paper/WindowEmpty.lean#L20)  
[`WilliamsSSE.Paper.Windows.empty`](Paper/WindowEmpty.lean#L36) · [`WilliamsSSE.Paper.Windows.exists_pair`](Paper/WindowNetwork.lean#L81) · [`WilliamsSSE.Paper.Windows.coded`](Paper/WindowNetwork.lean#L32) · [`WilliamsSSE.Paper.Windows.Pair.spec`](Paper/WindowNetwork.lean#L77) · [`WilliamsSSE.Paper.Windows.middle`](Paper/WindowMiddle.lean#L56)  
[`WilliamsSSE.Paper.Windows.count_middle`](Paper/WindowCount.lean#L15) · [`WilliamsSSE.Paper.Windows.Pair.forward`](Paper/WindowProducts.lean#L15) · [`WilliamsSSE.Paper.Windows.Pair.backward`](Paper/WindowProducts.lean#L29) · [`WilliamsSSE.Paper.Windows.incidence`](Paper/WindowComparison.lean#L20) · [`WilliamsSSE.Paper.Windows.alternating`](Paper/WindowComparison.lean#L34)  
[`WilliamsSSE.Paper.Conjugacy.delta_comp`](Paper/PathCharacters.lean#L16) · [`WilliamsSSE.Paper.Conjugacy.prescribed_zero`](Paper/PathCharacters.lean#L25) · [`WilliamsSSE.Paper.Conjugacy.delta_transport`](Paper/PathCharacters.lean#L37) · [`WilliamsSSE.Paper.Conjugacy.identify_mk`](Paper/PathTransport.lean#L24) · [`WilliamsSSE.Paper.Conjugacy.identify_inverse`](Paper/PathTransport.lean#L29)  
[`WilliamsSSE.Paper.Conjugacy.omega_comp`](Paper/PathTransport.lean#L34) · [`WilliamsSSE.Paper.Conjugacy.omega_transport`](Paper/PathTransport.lean#L41) · [`WilliamsSSE.Paper.Conjugacy.HigherBlock.Catalogue.extend_covers`](Paper/BlockOverlap.lean#L17) · [`WilliamsSSE.Paper.Conjugacy.HigherBlock.Catalogue.extend_overlap`](Paper/BlockOverlap.lean#L34) · [`WilliamsSSE.Paper.Conjugacy.HigherBlock.Expansion.phase`](Paper/BlockPeriodic.lean#L45)  
[`WilliamsSSE.Paper.Conjugacy.HigherBlock.Expansion.forward`](Paper/BlockPeriodic.lean#L21) · [`WilliamsSSE.Paper.Conjugacy.HigherBlock.Expansion.backward`](Paper/BlockPeriodic.lean#L27) · [`WilliamsSSE.Paper.Conjugacy.HigherBlock.recode`](Paper/BlockAction.lean#L22) · [`WilliamsSSE.Paper.Conjugacy.HigherBlock.Recoding.delta`](Paper/BlockAction.lean#L40) · [`WilliamsSSE.Paper.Conjugacy.HigherBlock.Recoding.omega`](Paper/BlockAction.lean#L46)  
[`WilliamsSSE.Paper.Conjugacy.HigherBlock.Recoding.independent`](Paper/BlockInvariance.lean#L21) · [`WilliamsSSE.Paper.Conjugacy.HigherBlock.Recoding.available`](Paper/BlockInvariance.lean#L31)  

**Definitions and data**  
[`Williams.Restriction.Windows.Catalogue`](Solutions/Sol_WilliamsSSE_direct.lean#L51010) · [`Williams.Restriction.Windows.Coded`](Solutions/Sol_WilliamsSSE_direct.lean#L51167) · [`WilliamsSSE.Paper.Windows.edge`](Paper/WindowEmpty.lean#L15) · [`WilliamsSSE.Paper.Windows.starts`](Paper/WindowEmpty.lean#L18) · [`WilliamsSSE.Paper.Windows.Pair`](Paper/WindowNetwork.lean#L62)  
[`WilliamsSSE.Paper.Windows.splice`](Paper/WindowMiddle.lean#L15) · [`WilliamsSSE.Paper.Windows.Both`](Paper/WindowComparison.lean#L15) · [`WilliamsSSE.Paper.Conjugacy.identify`](Paper/PathTransport.lean#L16) · [`WilliamsSSE.Paper.Conjugacy.HigherBlock.Catalogue`](Paper/BlockCatalogue.lean#L24) · [`WilliamsSSE.Paper.Conjugacy.HigherBlock.Expansion`](Paper/BlockRecoding.lean#L14)  
[`WilliamsSSE.Paper.Conjugacy.HigherBlock.Recoding`](Paper/BlockAction.lean#L17)  

<a id="claim-4-5"></a>

### Proposition 4.5 · Finite stopping and the induced isomorphism

[PDF p. 30](pdf/sse-decidability-identification.pdf#page=30) · [TeX line 2176](pdf/sse-decidability-identification.tex#L2176) · [Lean statements](Statements.lean#L724) · **Direct**

The map is coefficient reduction on the relative kernel. It takes the full periodic subgroup onto the smaller one. The induced map is bijective whenever each removed length occurs, even for a drop by several levels.

**Theorems**  
[`WilliamsSSE.Paper.Obstruction.reduce_val`](Paper/ObstructionDrop.lean#L25) · [`WilliamsSSE.Paper.Obstruction.reduce_image`](Paper/ObstructionDrop.lean#L31) · [`WilliamsSSE.Paper.Obstruction.descend_class`](Paper/ObstructionDrop.lean#L55) · [`WilliamsSSE.Paper.Obstruction.iso`](Paper/ObstructionStop.lean#L52) · [`WilliamsSSE.Paper.Obstruction.lift_iff`](Paper/ObstructionStop.lean#L30)  

<a id="claim-4-6"></a>

### Lemma 4.6 · Common short edges at the stated cutoff

[PDF p. 30](pdf/sse-decidability-identification.pdf#page=30) · [TeX line 2206](pdf/sse-decidability-identification.tex#L2206) · [Lean statements](Statements.lean#L731) · **Direct**

The finite multigraph is specified by its individual weighted edges. At each incidence length the two graphs share exactly the specified catalogue of retained paths. Both products restrict before any coefficient reduction. At length zero the first product counts the individual darts. The direct proof needs agreement through degree j and uses a single fitted delay height. The short-edge correspondence is the identity on the shared numbered delay sites transported by the marked positive routes at both ends. The quotient statement needs no specified correspondence. The canonical private subdivision is constructed from the multiplicities. The matching preserves endpoints, length, parallel edge number, elapsed time, and local arrow number. Each recorded length on a period d point is at most d. For arbitrary valid presentations with equal multiplicities below K, the last theorem produces a common fitted height and proves uniqueness of the named matching and both value formulas for every enumeration, with the two markings and the common lift supplied. The route to the companion is obtained one depth at a time by packing the incoming edge names. All positive source rows can then be restored without changing a periodic signal.

**Theorems**  
[`WilliamsSSE.Paper.Locality.improve`](Paper/LocalityFit.lean#L45) · [`WilliamsSSE.Paper.Locality.common`](Paper/LocalityCommon.lean#L18) · [`WilliamsSSE.Paper.Locality.exact_level`](Paper/LocalityCompare.lean#L17) · [`WilliamsSSE.Paper.Locality.realize_at`](Paper/LocalityModule.lean#L50) · [`WilliamsSSE.Paper.Locality.price_eq_vector`](Paper/LocalityVector.lean#L34)  
[`WilliamsSSE.Paper.Locality.single_height`](Paper/LocalityRead.lean#L31) · [`WilliamsSSE.Paper.Locality.quotient`](Paper/LocalityMatched.lean#L32) · [`WilliamsSSE.Paper.Forward.aligned`](Paper/ForwardCompanion.lean#L40) · [`Williams.Restriction.Truncation.vanish`](Solutions/Sol_WilliamsSSE_direct.lean#L52569) · [`Williams.Restriction.Chains.private_separation`](Solutions/Sol_WilliamsSSE_direct.lean#L51482)  
[`Williams.Restriction.common_step`](Solutions/Sol_WilliamsSSE_direct.lean#L51494) · [`WilliamsSSE.Paper.Subdivision.Weighted.Legal.retains`](Paper/PrivateWalk.lean#L35) · [`WilliamsSSE.Paper.Subdivision.names`](Paper/PrivateNames.lean#L25) · [`WilliamsSSE.Paper.Subdivision.parts`](Paper/PrivateLists.lean#L34) · [`WilliamsSSE.Paper.Subdivision.Names.realizes`](Paper/PrivateRealize.lean#L15)  
[`WilliamsSSE.Paper.Subdivision.alternates`](Paper/PrivateAlternation.lean#L14) · [`WilliamsSSE.Paper.Subdivision.separated`](Paper/PrivateKept.lean#L28) · [`WilliamsSSE.Paper.Subdivision.comparison`](Paper/PrivateAll.lean#L14) · [`WilliamsSSE.Paper.Subdivision.forward`](Paper/PrivateCount.lean#L48) · [`WilliamsSSE.Paper.Subdivision.backward`](Paper/PrivateBack.lean#L33)  
[`WilliamsSSE.Paper.Subdivision.retained_products`](Paper/PrivateProducts.lean#L38) · [`WilliamsSSE.Paper.Subdivision.first_step`](Paper/PrivateZero.lean#L17) · [`WilliamsSSE.Paper.Subdivision.zero_incidence`](Paper/PrivateZero.lean#L29) · [`WilliamsSSE.Paper.Subdivision.restrict_both`](Paper/PrivateRestrict.lean#L26) · [`WilliamsSSE.Paper.ShortEdges.PrivateGraph.label`](Paper/ShortTransition.lean#L46)  
[`WilliamsSSE.Paper.ShortEdges.PrivateGraph.sound`](Paper/ShortOnto.lean#L32) · [`WilliamsSSE.Paper.ShortEdges.PrivateGraph.realized`](Paper/ShortOnto.lean#L24) · [`WilliamsSSE.Paper.ShortEdges.PrivateGraph.distinct`](Paper/ShortInjective.lean#L20) · [`WilliamsSSE.Paper.ShortEdges.PrivateGraph.first`](Paper/ShortOriginal.lean#L20) · [`WilliamsSSE.Paper.ShortEdges.PrivateGraph.numbers`](Paper/ShortLocate.lean#L25)  
[`WilliamsSSE.Paper.ShortEdges.PrivateGraph.decode`](Paper/ShortRead.lean#L46) · [`WilliamsSSE.Paper.ShortEdges.PrivateGraph.short`](Paper/ShortPeriodLength.lean#L46) · [`WilliamsSSE.Paper.ShortEdges.PrivateGraph.injective_literal`](Paper/ShortIdentify.lean#L47) · [`WilliamsSSE.Paper.ShortEdges.PrivateGraph.align`](Paper/ShortAlign.lean#L42) · [`WilliamsSSE.Paper.ShortEdges.PrivateGraph.Matches.unique`](Paper/ShortAgreement.lean#L31)  
[`WilliamsSSE.Paper.ShortEdges.PrivateGraph.matched`](Paper/ShortAgreement.lean#L45) · [`WilliamsSSE.Paper.ShortEdges.PrivateGraph.witness`](Paper/ShortWitness.lean#L26) · [`WilliamsSSE.Paper.ShortEdges.PrivateGraph.comparison`](Paper/ShortValue.lean#L29) · [`WilliamsSSE.Paper.ShortEdges.PrivateGraph.agrees`](Paper/ShortCutoff.lean#L37) · [`WilliamsSSE.Paper.ShortEdges.PrivateGraph.common`](Paper/ShortComparison.lean#L29)  
[`WilliamsSSE.Paper.ShortEdges.pivot_name`](Paper/ShortPivot.lean#L33) · [`WilliamsSSE.Paper.ShortEdges.Cover.descend`](Paper/ShortDescend.lean#L19) · [`WilliamsSSE.Paper.ShortEdges.Cover.lift`](Paper/ShortLift.lean#L30) · [`WilliamsSSE.Paper.ShortEdges.Cover.trace`](Paper/ShortSignal.lean#L24) · [`WilliamsSSE.Paper.ShortEdges.Lower.restore`](Paper/ShortFeeders.lean#L38)  
[`WilliamsSSE.Paper.ShortEdges.Companion.project`](Paper/ShortModel.lean#L18)  

**Definitions and data**  
[`WilliamsSSE.Paper.Transport.neutralMatch`](Paper/TransportNeutral.lean#L62) · [`WilliamsSSE.Paper.Transport.AtHeight`](Paper/TransportAt.lean#L47) · [`WilliamsSSE.Paper.Subdivision.Weighted`](Paper/PrivateEdges.lean#L14) · [`WilliamsSSE.Paper.Subdivision.Weighted.short`](Paper/PrivateEdges.lean#L22) · [`WilliamsSSE.Paper.Subdivision.Weighted.Node`](Paper/PrivateEdges.lean#L25)  
[`WilliamsSSE.Paper.Subdivision.Weighted.Dart`](Paper/PrivateEdges.lean#L27) · [`WilliamsSSE.Paper.Subdivision.Weighted.distances`](Paper/PrivateDistances.lean#L45) · [`WilliamsSSE.Paper.Subdivision.Weighted.Legal`](Paper/PrivateWalk.lean#L19) · [`WilliamsSSE.Paper.Subdivision.Names.graph`](Paper/PrivateGraph.lean#L21) · [`WilliamsSSE.Paper.Subdivision.EqualCosts`](Paper/PrivateCommon.lean#L15)  
[`WilliamsSSE.Paper.Subdivision.joins`](Paper/PrivateCount.lean#L15) · [`WilliamsSSE.Paper.ShortEdges.PrivateGraph.Vertex`](Paper/ShortVertices.lean#L30) · [`WilliamsSSE.Paper.ShortEdges.PrivateGraph.graph`](Paper/ShortTransition.lean#L41) · [`WilliamsSSE.Paper.ShortEdges.PrivateGraph.weight`](Paper/ShortTransition.lean#L33) · [`WilliamsSSE.Paper.ShortEdges.PrivateGraph.count`](Paper/ShortVertices.lean#L21)  
[`WilliamsSSE.Paper.ShortEdges.PrivateGraph.key`](Paper/ShortTransition.lean#L37) · [`WilliamsSSE.Paper.ShortEdges.PrivateGraph.site`](Paper/ShortVertices.lean#L45) · [`WilliamsSSE.Paper.ShortEdges.PrivateGraph.prev`](Paper/ShortTransition.lean#L20) · [`WilliamsSSE.Paper.ShortEdges.PrivateGraph.Allowed`](Paper/ShortAllowed.lean#L20) · [`WilliamsSSE.Paper.ShortEdges.PrivateGraph.cover`](Paper/ShortChart.lean#L38)  
[`WilliamsSSE.Paper.ShortEdges.PrivateGraph.name`](Paper/ShortNames.lean#L28) · [`WilliamsSSE.Paper.ShortEdges.PrivateGraph.literal`](Paper/ShortRead.lean#L35) · [`WilliamsSSE.Paper.ShortEdges.PrivateGraph.Tracks`](Paper/ShortAlign.lean#L37) · [`WilliamsSSE.Paper.ShortEdges.PrivateGraph.Matches`](Paper/ShortAgreement.lean#L27) · [`WilliamsSSE.Paper.ShortEdges.PrivateGraph.Agree`](Paper/ShortCutoff.lean#L26)  
[`WilliamsSSE.Paper.ShortEdges.Rows`](Paper/ShortRows.lean#L15) · [`WilliamsSSE.Paper.ShortEdges.Copies`](Paper/ShortColumns.lean#L16) · [`WilliamsSSE.Paper.ShortEdges.Motion`](Paper/ShortMotion.lean#L16) · [`WilliamsSSE.Paper.ShortEdges.Cover`](Paper/ShortCover.lean#L21)  

<a id="section-5"></a>

## 5. Matching the return at one vertex

<a id="claim-5-1"></a>

### Lemma 5.1 · Forcing three parallel edges

[PDF p. 32](pdf/sse-decidability-identification.pdf#page=32) · [TeX line 2322](pdf/sse-decidability-identification.tex#L2322) · [Lean statements](Statements.lean#L808) · **Direct**

The Perron hypothesis yields a power with all entries at least two. A marked trail with a long return time supplies three paths. A sequence of rectangular factorizations shortens them while maintaining primitivity.

**Theorems**  
[`WilliamsSSE.Paper.Parallel.product`](Paper/ParallelMove.lean#L30) · [`WilliamsSSE.Paper.Parallel.full`](Paper/ParallelMove.lean#L51) · [`WilliamsSSE.Paper.Parallel.advance`](Paper/ParallelPowers.lean#L23) · [`WilliamsSSE.Paper.Parallel.shorten`](Paper/ParallelTriple.lean#L16) · [`WilliamsSSE.Paper.Parallel.parallel`](Paper/ParallelPerron.lean#L38)  

<a id="claim-5-2"></a>

### Lemma 5.2 · A matched marker with all prescribed orbit counts

[PDF p. 33](pdf/sse-decidability-identification.pdf#page=33) · [TeX line 2419](pdf/sse-decidability-identification.tex#L2419) · [Lean statements](Statements.lean#L815) · **Direct**

Both return series agree. The two complementary matrices have the same Perron value strictly between one and the common ambient value. Exact counts are kept through the requested level, and at least the smaller of two and each ambient orbit count thereafter.

**Theorems**  
[`WilliamsSSE.Marker.paired`](Solutions/Sol_WilliamsSSE_direct.lean#L46742) · [`WilliamsSSE.Marker.Pin.same`](Solutions/Sol_WilliamsSSE_direct.lean#L46808) · [`WilliamsSSE.Perron.common`](Solutions/Sol_WilliamsSSE_direct.lean#L47802) · [`WilliamsSSE.Paper.Parallel.multiple`](Paper/ParallelTwo.lean#L38) · [`WilliamsSSE.Paper.Parallel.early`](Paper/ParallelEarly.lean#L36)  
[`WilliamsSSE.Paper.Parallel.later`](Paper/ParallelEarly.lean#L46) · [`WilliamsSSE.Paper.Parallel.matched`](Paper/ParallelMarker.lean#L33)  

<a id="claim-5-3"></a>

### Lemma 5.3 · Logarithmic word length for protected cycles

[PDF p. 34](pdf/sse-decidability-identification.pdf#page=34) · [TeX line 2462](pdf/sse-decidability-identification.tex#L2462) · [Lean statements](Statements.lean#L824) · **Direct**

An explicit logarithmic window separates all phases through the fixed stopping level and exactly one orbit of each subsequent required length. The induced graph is the shift permutation, with at least one unused word. The bound counts the vertices of the entire word graph.

**Theorems**  
[`WilliamsSSE.Paper.Protected.avoid`](Paper/ProtectedEscape.lean#L36) · [`WilliamsSSE.Paper.Protected.fresh`](Paper/ProtectedNew.lean#L14) · [`WilliamsSSE.Paper.Protected.Family.induced`](Paper/ProtectedInduced.lean#L39) · [`WilliamsSSE.Paper.Protected.logarithmic`](Paper/ProtectedLength.lean#L47) · [`WilliamsSSE.Paper.Protected.polynomial`](Paper/ProtectedWords.lean#L49)  
[`WilliamsSSE.Paper.Protected.sparse`](Paper/ProtectedSparse.lean#L23) · [`WilliamsSSE.Paper.Protected.complement`](Paper/ProtectedSparse.lean#L39)  

**Definitions and data**  
[`WilliamsSSE.Paper.Protected.Family`](Paper/ProtectedFamily.lean#L58)  

<a id="section-6"></a>

## 6. Equal low terms and positive high terms

<a id="claim-6-algebra"></a>

### Section 6, series algebra · The weighted series algebra, the matrix norm and the larger disk

[TeX line 2588](pdf/sse-decidability-identification.tex#L2588) · [Lean statements](Statements.lean#L834) · **Direct**

The carrier is exactly the set of series whose weighted absolute sum is finite. Scaling the coefficients identifies this Banach space with real ℓ¹. Matrix estimates include both empty dimensions. A bound at a larger positive radius yields entrywise complex analyticity on a neighborhood of the closed disk.

**Theorems**  
[`WilliamsSSE.Paper.Series.sum_iff`](Paper/SeriesAlgebra.lean#L13) · [`WilliamsSSE.Paper.Series.member`](Paper/SeriesAlgebra.lean#L36) · [`WilliamsSSE.Paper.Series.injective`](Paper/SeriesCoordinates.lean#L29) · [`WilliamsSSE.Paper.Series.surjective`](Paper/SeriesCoordinates.lean#L38) · [`WilliamsSSE.Paper.Series.diskComplete`](Paper/SeriesBanach.lean#L26)  
[`WilliamsSSE.Paper.Series.banach`](Paper/SeriesBanach.lean#L47) · [`WilliamsSSE.Paper.Series.size_iff`](Paper/SeriesBanach.lean#L33) · [`WilliamsSSE.Paper.Series.rowNorm_le`](Paper/SeriesRows.lean#L18) · [`WilliamsSSE.Paper.Series.transpose`](Paper/SeriesRows.lean#L34) · [`WilliamsSSE.Paper.Series.rowNorm_mul`](Paper/SeriesRows.lean#L42)  
[`WilliamsSSE.Paper.Series.bound_iff`](Paper/SeriesTruncations.lean#L26) · [`WilliamsSSE.Paper.Series.matrix_iff`](Paper/SeriesTruncations.lean#L37) · [`WilliamsSSE.Paper.Series.analytic_disk`](Paper/SeriesDisk.lean#L32) · [`WilliamsSSE.Paper.Series.analytic_matrix`](Paper/SeriesDisk.lean#L46)  

**Definitions and data**  
[`Williams.Crossing.Inside`](Solutions/Sol_WilliamsSSE_direct.lean#L38932) · [`Williams.Rounding.Size`](Solutions/Sol_WilliamsSSE_direct.lean#L29876) · [`Williams.Rounding.Bound`](Solutions/Sol_WilliamsSSE_direct.lean#L31777) · [`WilliamsSSE.Paper.Series.disk`](Paper/SeriesAlgebra.lean#L30) · [`WilliamsSSE.Paper.Series.coordinates`](Paper/SeriesCoordinates.lean#L12)  
[`WilliamsSSE.Paper.Series.isometry`](Paper/SeriesBanach.lean#L22) · [`WilliamsSSE.Paper.Series.diskRing`](Paper/SeriesBanach.lean#L12) · [`WilliamsSSE.Paper.Series.diskAlgebra`](Paper/SeriesBanach.lean#L17) · [`WilliamsSSE.Paper.Series.rowNorm`](Paper/SeriesRows.lean#L15)  

<a id="claim-6-1"></a>

### Proposition 6.1 · Paired normalization at every sufficiently large dyadic cutoff

[PDF p. 36](pdf/sse-decidability-identification.pdf#page=36) · [TeX line 2603](pdf/sse-decidability-identification.tex#L2603) · [Lean statements](Statements.lean#L859) · **Direct**

The two routes lead to the same phase choices. The formal construction uses the single-loop implementation described at the end of the section, including the separate loop at the cutoff. For K = 2^T the cut is H = T^5 + 1. The uniform estimates are explicit powers of 4^(T^4), with bounds at a strictly larger radius. The input theorem starts from the two primitive graphs and an ordered stationary isomorphism. One common choice of data works at all sufficiently large dyadic stages. It includes both analytic estimates, all short orbit multiplicities, the longer requested lengths and independent phase instructions. The positive central root is unique and the residue giving the leading square root is positive.

**Theorems**  
[`WilliamsSSE.Perron.joint`](Solutions/Sol_WilliamsSSE_direct.lean#L48325) · [`WilliamsSSE.Duration.equal_cycles`](Solutions/Sol_WilliamsSSE_direct.lean#L76547) · [`WilliamsSSE.Paper.Normalization.paired`](Paper/NormalAll.lean#L25) · [`WilliamsSSE.Paper.Normalization.dimensions`](Paper/NormalAll.lean#L45) · [`WilliamsSSE.Paper.Normalization.translate`](Paper/NormalAll.lean#L53)  
[`WilliamsSSE.Paper.Normalization.subexponential`](Paper/NormalScale.lean#L22) · [`WilliamsSSE.Paper.Normalization.short`](Paper/NormalSupply.lean#L32) · [`WilliamsSSE.Paper.Normalization.supply`](Paper/NormalSupply.lean#L51) · [`WilliamsSSE.Paper.Normalization.Paired.phases`](Paper/NormalChoices.lean#L28) · [`WilliamsSSE.Paper.Normalization.paired_analytic`](Paper/NormalFull.lean#L33)  
[`WilliamsSSE.Paper.Normalization.Chosen.uniform`](Paper/NormalUniform.lean#L21) · [`WilliamsSSE.Paper.Normalization.at_stages`](Paper/NormalJointStage.lean#L21) · [`WilliamsSSE.Paper.Normalization.normalize`](Paper/NormalJoint.lean#L32) · [`WilliamsSSE.Paper.Normalization.paired_normalization`](Paper/NormalJoint.lean#L44) · [`WilliamsSSE.Paper.Normalization.Together.root`](Paper/NormalResidue.lean#L22)  
[`WilliamsSSE.Paper.Normalization.residue_scale`](Paper/NormalResidue.lean#L34) · [`WilliamsSSE.Paper.Normalization.small_parameter`](Paper/NormalResidue.lean#L40) · [`WilliamsSSE.Paper.Normalization.eventual_loss`](Paper/NormalTolerance.lean#L19) · [`WilliamsSSE.Paper.Normalization.eventual_size`](Paper/NormalTolerance.lean#L29) · [`WilliamsSSE.Paper.Normalization.Together.one_degree`](Paper/NormalProtected.lean#L27)  
[`WilliamsSSE.Paper.Normalization.Together.sites`](Paper/NormalSites.lean#L27) · [`WilliamsSSE.Paper.Normalization.extend_phases`](Paper/NormalPrescribe.lean#L22) · [`WilliamsSSE.Paper.Normalization.Together.instructions`](Paper/NormalAllPhases.lean#L31) · [`WilliamsSSE.Paper.Normalization.Together.independent`](Paper/NormalIndependent.lean#L22)  

**Definitions and data**  
[`WilliamsSSE.Paper.Normalization.Paired`](Paper/NormalPair.lean#L27) · [`WilliamsSSE.Paper.Normalization.Side`](Paper/NormalSide.lean#L19) · [`WilliamsSSE.Paper.Normalization.Presented`](Paper/NormalBoard.lean#L21) · [`WilliamsSSE.Paper.Normalization.LowPart`](Paper/NormalDiagonal.lean#L16) · [`WilliamsSSE.Paper.Normalization.HighPart`](Paper/NormalTail.lean#L20)  
[`WilliamsSSE.Paper.Normalization.Changes`](Paper/NormalChanges.lean#L36) · [`WilliamsSSE.Paper.Normalization.After`](Paper/NormalAfter.lean#L48) · [`WilliamsSSE.Paper.Normalization.Together`](Paper/NormalJointData.lean#L21) · [`WilliamsSSE.Paper.Normalization.Normalizes`](Paper/NormalJoint.lean#L21) · [`WilliamsSSE.Paper.Normalization.Protected`](Paper/NormalProtected.lean#L24)  
[`WilliamsSSE.Paper.Normalization.FreeAt`](Paper/NormalFreeSites.lean#L29)  

<a id="claim-6-uniform"></a>

### Section 6, uniform estimates · One explicit logarithmic loss and analyticity for all the phase choices

[TeX line 2934](pdf/sse-decidability-identification.tex#L2934) · [Lean statements](Statements.lean#L896) · **Direct**

With K = 2^T and H = T^5+1 the common factor is (4^(T^4))^300. The logarithm of the factor divided by H tends to zero. Both rows of estimates use the same radius r and the same leading scale (νh)^H. The low-part inverse lies in the weighted series algebra. The analytic assertion applies to each entry of the remainder after the prescribed phase changes.

**Theorems**  
[`WilliamsSSE.Paper.Normalization.subexponential`](Paper/NormalScale.lean#L22) · [`WilliamsSSE.Paper.Normalization.translate`](Paper/NormalAll.lean#L53) · [`WilliamsSSE.Paper.Normalization.loss_limit`](Paper/NormalWindow.lean#L19) · [`WilliamsSSE.Paper.Normalization.Chosen.window`](Paper/NormalWindow.lean#L46) · [`WilliamsSSE.Paper.Normalization.Chosen.tail`](Paper/NormalAnalytic.lean#L34)  
[`WilliamsSSE.Paper.Normalization.Chosen.internal`](Paper/NormalBanach.lean#L42) · [`WilliamsSSE.Paper.Normalization.paired_analytic`](Paper/NormalFull.lean#L33) · [`WilliamsSSE.Paper.Normalization.Chosen.uniform`](Paper/NormalUniform.lean#L21)  

**Definitions and data**  
[`WilliamsSSE.Timing.budget`](Solutions/Sol_WilliamsSSE_direct.lean#L77107) · [`WilliamsSSE.Timing.length`](Solutions/Sol_WilliamsSSE_direct.lean#L77104) · [`WilliamsSSE.Paper.Normalization.Chosen`](Paper/NormalScale.lean#L64) · [`WilliamsSSE.Paper.Normalization.uniformLoss`](Paper/NormalWindow.lean#L13) · [`WilliamsSSE.Paper.Normalization.factorBase`](Paper/NormalWindow.lean#L15)  
[`WilliamsSSE.Paper.Normalization.within`](Paper/NormalWindow.lean#L17) · [`WilliamsSSE.Paper.Normalization.TailEstimates`](Paper/NormalAnalytic.lean#L16) · [`WilliamsSSE.Paper.Normalization.InverseBound`](Paper/NormalBanach.lean#L36) · [`WilliamsSSE.Paper.Normalization.Estimates`](Paper/NormalFull.lean#L23)  

<a id="section-7"></a>

## 7. Lifting a prescribed isomorphism on the marks

<a id="claim-7-1"></a>

### Lemma 7.1 · Redundant generators and the finite quotient

[PDF p. 43](pdf/sse-decidability-identification.pdf#page=43) · [TeX line 3086](pdf/sse-decidability-identification.tex#L3086) · [Lean statements](Statements.lean#L915) · **Direct**

The group may be infinitely generated. Only the chosen finite family of lifts is compressed. Finiteness is a separate conclusion alongside the cardinal bound.

**Theorems**  
[`Williams.Marks.compress`](Solutions/Sol_WilliamsSSE_direct.lean#L55126) · [`Williams.Marks.align`](Solutions/Sol_WilliamsSSE_direct.lean#L55222) · [`WilliamsSSE.Paper.ReductionLists.shorten`](Paper/ListsCompress.lean#L23) · [`WilliamsSSE.Paper.ReductionLists.killed_image`](Paper/ListsQuotient.lean#L12) · [`WilliamsSSE.Paper.ReductionLists.quotient`](Paper/ListsQuotient.lean#L31)  

<a id="claim-7-2"></a>

### Proposition 7.2 · An integral lift with both evaluation identities

[PDF p. 43](pdf/sse-decidability-identification.pdf#page=43) · [TeX line 3126](pdf/sse-decidability-identification.tex#L3126) · [Lean statements](Statements.lean#L922) · **Direct**

Uses the common module for the prescribed action, with matching lifts at the common normalizer and the transported positive functional. Both divisibility identities are polynomial equalities. The positive row statement allows arbitrary independent rescalings.

**Theorems**  
[`Williams.Marks.triangular`](Solutions/Sol_WilliamsSSE_direct.lean#L55641) · [`Williams.Marks.polynomial_reduced`](Solutions/Sol_WilliamsSSE_direct.lean#L55926) · [`WilliamsSSE.Bridge.corrected`](Solutions/Sol_WilliamsSSE_direct.lean#L61612) · [`WilliamsSSE.Paper.Interpolation.blocks`](Paper/InterpolationBlocks.lean#L32) · [`WilliamsSSE.Paper.Interpolation.Arc.line`](Paper/InterpolationLine.lean#L30)  
[`WilliamsSSE.Paper.Interpolation.polynomial`](Paper/InterpolationPolynomial.lean#L60) · [`Williams.Marks.polynomial_pair`](Solutions/Sol_WilliamsSSE_direct.lean#L55894)  

**Definitions and data**  
[`WilliamsSSE.Paper.Interpolation.Result`](Paper/InterpolationBlocks.lean#L49)  

<a id="section-8"></a>

## 8. A real path with fixed determinant

<a id="claim-8-1"></a>

### Proposition 8.1 · Analytic paths and the degree of the left multiplier

[PDF p. 45](pdf/sse-decidability-identification.pdf#page=45) · [TeX line 3277](pdf/sse-decidability-identification.tex#L3277) · [Lean statements](Statements.lean#L932) · **Direct**

The realization retains both full jets, the determinant and the actual maximum entry degree plus 4(K+1). The small high-coefficient bound is distinct from the coarser maximum over all degrees. The residue and the limits give both continuous leading vectors and the specified endpoint values.

**Theorems**  
[`WilliamsSSE.Paper.Interpolation.corrected`](Paper/InterpolationGauge.lean#L21) · [`Williams.Transport.two_point`](Solutions/Sol_WilliamsSSE_direct.lean#L38598) · [`WilliamsSSE.Paper.Interpolation.degree`](Paper/InterpolationDegree.lean#L28) · [`WilliamsSSE.Paper.Interpolation.input`](Paper/InterpolationInput.lean#L43) · [`WilliamsSSE.Paper.Interpolation.Result.curves`](Paper/InterpolationJoined.lean#L34)  
[`WilliamsSSE.Paper.Interpolation.real_path`](Paper/InterpolationReal.lean#L70)  

**Definitions and data**  
[`WilliamsSSE.Paper.Interpolation.Multipliers`](Paper/InterpolationMultiply.lean#L28) · [`WilliamsSSE.Paper.Interpolation.ScaleData`](Paper/InterpolationScale.lean#L41) · [`WilliamsSSE.Paper.Interpolation.Deformation`](Paper/InterpolationReal.lean#L44)  

<a id="section-9"></a>

## 9. Integral approximation with an exact endpoint

<a id="claim-9-1"></a>

### Lemma 9.1 · Integral tracking on both sides

[PDF p. 49](pdf/sse-decidability-identification.pdf#page=49) · [TeX line 3537](pdf/sse-decidability-identification.tex#L3537) · [Lean statements](Statements.lean#L943) · **Direct**

An arbitrary partition with sufficiently small maximum step works. The right target in Coupled is the inverse of the prescribed path, so both products end at the prescribed matrices. Each of the eight parameters has a bound of ε/8. The exponential comparison is uniform up to any fixed upper bound on the radii below one.

**Theorems**  
[`WilliamsSSE.Paper.Tracking.integral`](Paper/TrackingIntegral.lean#L17) · [`WilliamsSSE.Paper.Tracking.products`](Paper/TrackingRegime.lean#L30) · [`WilliamsSSE.Paper.Tracking.overhead`](Paper/TrackingRate.lean#L38) · [`WilliamsSSE.Paper.Tracking.applicable`](Paper/TrackingRegime.lean#L14)  

**Definitions and data**  
[`Williams.Rounding.WeightedPath`](Solutions/Sol_WilliamsSSE_direct.lean#L33904) · [`Williams.Rounding.Coupled`](Solutions/Sol_WilliamsSSE_direct.lean#L34125) · [`Williams.Rounding.ClosePair`](Solutions/Sol_WilliamsSSE_direct.lean#L34111) · [`Williams.Rounding.Move`](Solutions/Sol_WilliamsSSE_direct.lean#L34066) · [`Williams.Rounding.Reversible`](Solutions/Sol_WilliamsSSE_direct.lean#L32640)  
[`Williams.Rounding.Eight`](Solutions/Sol_WilliamsSSE_direct.lean#L32554) · [`Williams.Rounding.Tiny`](Solutions/Sol_WilliamsSSE_direct.lean#L32466) · [`WilliamsSSE.Paper.Tracking.Partition`](Paper/TrackingGrid.lean#L15) · [`WilliamsSSE.Paper.Tracking.Fine`](Paper/TrackingGrid.lean#L21) · [`WilliamsSSE.Paper.Tracking.Small`](Paper/TrackingRate.lean#L35)  

<a id="section-10"></a>

## 10. From integral paths to positive words

<a id="claim-10-1"></a>

### Proposition 10.1 · The finite test and the action on generators

[PDF p. 57](pdf/sse-decidability-identification.pdf#page=57) · [TeX line 4153](pdf/sse-decidability-identification.tex#L4153) · [Lean statements](Statements.lean#L959) · **Direct**

The direct block D in Lean denotes I minus the direct return polynomial. The tests use real polynomials. The unit ideal hypothesis is needed for the extension to every generator. The last result constructs real witnesses under analytic slack.

**Theorems**  
[`Williams.Crossing.certificate_to_sse`](Solutions/Sol_WilliamsSSE_direct.lean#L42532) · [`Williams.Crossing.certificate_to_action`](Solutions/Sol_WilliamsSSE_direct.lean#L43927) · [`Williams.Crossing.certificate_to_word`](Solutions/Sol_WilliamsSSE_direct.lean#L44413) · [`Williams.Crossing.common_certificates`](Solutions/Sol_WilliamsSSE_direct.lean#L42801)  

**Definitions and data**  
[`Williams.Crossing.Window`](Solutions/Sol_WilliamsSSE_direct.lean#L41786) · [`Williams.Crossing.RootTest`](Solutions/Sol_WilliamsSSE_direct.lean#L42291) · [`Williams.Crossing.PrefixInverse`](Solutions/Sol_WilliamsSSE_direct.lean#L42475) · [`Williams.Crossing.TestGraph`](Solutions/Sol_WilliamsSSE_direct.lean#L42502) · [`Williams.Crossing.LowList`](Solutions/Sol_WilliamsSSE_direct.lean#L42410)  
[`Williams.Crossing.TestRemainder`](Solutions/Sol_WilliamsSSE_direct.lean#L42379) · [`Williams.Crossing.Lifted`](Solutions/Sol_WilliamsSSE_direct.lean#L41498) · [`Williams.Crossing.SignedTest`](Solutions/Sol_WilliamsSSE_direct.lean#L42340)  

<a id="claim-10-2"></a>

### Example 10.2 · The three-mark example at cutoff 65,536

[PDF p. 59](pdf/sse-decidability-identification.pdf#page=59) · [TeX line 4283](pdf/sse-decidability-identification.tex#L4283) · [Lean statements](Statements.lean#L973) · **Direct**

The proof uses the displayed dyadic constants and the four factors in their displayed order. It exhibits the coefficient −1, the polynomial comparison, the full determinant, and the row and column relations. The conclusion applies to every pair of unit expansions.

**Theorems**  
[`WilliamsSSE.Paper.Forbidden.data`](Paper/ForbiddenWindow.lean#L53) · [`WilliamsSSE.Paper.Forbidden.formula`](Paper/ForbiddenWord.lean#L31) · [`WilliamsSSE.Paper.Forbidden.finish`](Paper/ForbiddenWord.lean#L64) · [`WilliamsSSE.Paper.Forbidden.first_return`](Paper/ForbiddenIdentity.lean#L51) · [`WilliamsSSE.Paper.Forbidden.second_return`](Paper/ForbiddenIdentity.lean#L57)  
[`WilliamsSSE.Paper.Forbidden.impossible`](Paper/ForbiddenCut.lean#L58) · [`WilliamsSSE.Paper.Forbidden.denominator`](Paper/ForbiddenAll.lean#L46) · [`WilliamsSSE.Paper.Forbidden.inverse_coeff`](Paper/ForbiddenAll.lean#L24) · [`WilliamsSSE.Paper.Forbidden.reciprocal_prefix`](Paper/ForbiddenSeries.lean#L24) · [`WilliamsSSE.Paper.Forbidden.integral_source`](Paper/ForbiddenSeries.lean#L29)  
[`WilliamsSSE.Paper.Forbidden.cut`](Paper/ForbiddenCut.lean#L38) · [`WilliamsSSE.Paper.Forbidden.error_formula`](Paper/ForbiddenRowInverse.lean#L45) · [`WilliamsSSE.Paper.Forbidden.all`](Paper/ForbiddenAll.lean#L28) · [`WilliamsSSE.Paper.Forbidden.Side.row_norm`](Paper/ForbiddenError.lean#L39) · [`WilliamsSSE.Paper.Forbidden.lead`](Paper/ForbiddenSigns.lean#L24)  
[`WilliamsSSE.Paper.Forbidden.determinant`](Paper/ForbiddenDeterminant.lean#L26) · [`WilliamsSSE.Paper.Forbidden.AtRoot.unique`](Paper/ForbiddenRoot.lean#L36) · [`WilliamsSSE.Paper.Forbidden.AtRoot.test`](Paper/ForbiddenResidual.lean#L35) · [`WilliamsSSE.Paper.Forbidden.row_inverse`](Paper/ForbiddenRowInverse.lean#L28) · [`WilliamsSSE.Paper.Forbidden.AtRoot.unscaled`](Paper/ForbiddenInside.lean#L50)  
[`WilliamsSSE.Paper.Forbidden.AtRoot.sign`](Paper/ForbiddenSigns.lean#L42) · [`WilliamsSSE.Paper.Forbidden.block_eq`](Paper/ForbiddenConclusion.lean#L24) · [`WilliamsSSE.Paper.Forbidden.Side.test`](Paper/ForbiddenTest.lean#L25) · [`WilliamsSSE.Paper.Forbidden.example_result`](Paper/ForbiddenConclusion.lean#L40)  

<a id="section-11"></a>

## 11. Returning to original time and joining components

<a id="claim-11-1"></a>

### Theorem 11.1 · Elimination and extension with the prescribed product

[PDF p. 61](pdf/sse-decidability-identification.pdf#page=61) · [TeX line 4432](pdf/sse-decidability-identification.tex#L4432) · [Lean statements](Statements.lean#L999) · **Direct**

A recurrent model is connected to the input by an actual word. Empty models are allowed. Each return test supplies a matched pair of primitive phase blocks. For a fixed lag datum the conclusion preserves the whole forward matrix after a common delay. The rectangular products are checked on the displayed blocks. The middle block in the deletion formula can have any finite size and no internal arrows.

**Theorems**  
[`Williams.Components.recurrent_model`](Solutions/Sol_WilliamsSSE_direct.lean#L8850) · [`Williams.Components.recurrent_reduction`](Solutions/Sol_WilliamsSSE_direct.lean#L8735) · [`Williams.Components.ordered_extension`](Solutions/Sol_WilliamsSSE_direct.lean#L8457) · [`Williams.Components.prescribed_reduction`](Solutions/Sol_WilliamsSSE_direct.lean#L9771) · [`Williams.Components.extension_criterion`](Solutions/Sol_WilliamsSSE_direct.lean#L9799)  
[`Williams.PositiveDelay.ordered_iff`](Solutions/Sol_WilliamsSSE_direct.lean#L12215) · [`Williams.PositiveDelay.word_decision`](Solutions/Sol_WilliamsSSE_direct.lean#L12777) · [`WilliamsSSE.Paper.BlockCuts.first`](Paper/BlockTransient.lean#L26) · [`WilliamsSSE.Paper.BlockCuts.second`](Paper/BlockTransient.lean#L37) · [`WilliamsSSE.Paper.BlockCuts.remove`](Paper/BlockTransient.lean#L42)  
[`WilliamsSSE.Paper.BlockCuts.prefix_pair`](Paper/BlockFactors.lean#L14) · [`WilliamsSSE.Paper.BlockCuts.suffix_pair`](Paper/BlockFactors.lean#L19) · [`WilliamsSSE.Paper.BlockCuts.prefix_word`](Paper/BlockFactors.lean#L24) · [`WilliamsSSE.Paper.BlockCuts.suffix_word`](Paper/BlockFactors.lean#L27)  

**Definitions and data**  
[`Williams.Components.RecurrentModel`](Solutions/Sol_WilliamsSSE_direct.lean#L8818) · [`Williams.Components.Choice`](Solutions/Sol_WilliamsSSE_direct.lean#L9708) · [`Williams.Components.TestReturn`](Solutions/Sol_WilliamsSSE_direct.lean#L9718) · [`Williams.Components.ByReturns`](Solutions/Sol_WilliamsSSE_direct.lean#L9758) · [`Williams.Components.Realizes`](Solutions/Sol_WilliamsSSE_direct.lean#L7259)  
[`WilliamsSSE.Paper.BlockCuts.transient`](Paper/BlockTransient.lean#L18) · [`WilliamsSSE.Paper.BlockCuts.forward`](Paper/BlockTransient.lean#L20) · [`WilliamsSSE.Paper.BlockCuts.reverse`](Paper/BlockTransient.lean#L23)  

<a id="section-12"></a>

## 12. Selecting all component actions simultaneously

<a id="claim-12-1"></a>

### Lemma 12.1 · Perron signs on the stable row spaces

[PDF p. 68](pdf/sse-decidability-identification.pdf#page=68) · [TeX line 4905](pdf/sse-decidability-identification.tex#L4905) · [Lean statements](Statements.lean#L1023) · **Direct**

The model uses actual rational stable subspaces and linear equivalences preserving stationary groups and every upper set. A common time at which the sign test is read can differ from the period used to define the stationary groups. The two further delays are independent, with a literal natural lag pair at the original time.

**Theorems**  
[`WilliamsSSE.Paper.Clearing.Base.image_at`](Paper/ClearingFitting.lean#L58) · [`WilliamsSSE.Paper.Clearing.Base.kernel_at`](Paper/ClearingFitting.lean#L38) · [`WilliamsSSE.Paper.Clearing.Base.rep`](Paper/ClearingRep.lean#L32) · [`WilliamsSSE.Paper.Clearing.Rep.equal`](Paper/ClearingDirectLimit.lean#L22) · [`WilliamsSSE.Paper.Clearing.group_iff`](Paper/ClearingDirectLimit.lean#L40)  
[`WilliamsSSE.Paper.Clearing.extend_eval`](Paper/ClearingIntrinsic.lean#L46) · [`WilliamsSSE.Paper.Clearing.Iso.clears`](Paper/ClearingPairs.lean#L31) · [`WilliamsSSE.Paper.Clearing.Reads.action`](Paper/ClearingActions.lean#L25) · [`WilliamsSSE.Paper.Clearing.multipliers`](Paper/ClearingColor.lean#L23) · [`WilliamsSSE.Paper.Clearing.plus_iff`](Paper/ClearingPerron.lean#L49)  
[`Williams.PositiveDelay.weighted_tests`](Solutions/Sol_WilliamsSSE_direct.lean#L10110) · [`Williams.PositiveDelay.delay_bound`](Solutions/Sol_WilliamsSSE_direct.lean#L10146) · [`Williams.PositiveDelay.sign_bound`](Solutions/Sol_WilliamsSSE_direct.lean#L10457) · [`WilliamsSSE.Paper.Clearing.signed_criterion`](Paper/ClearingLemma.lean#L33) · [`WilliamsSSE.Paper.Clearing.FilteredIso.lemma_sign`](Paper/ClearingAmbient.lean#L55)  
[`WilliamsSSE.Paper.Clearing.intrinsic_of_lag`](Paper/ClearingLinear.lean#L53)  

**Definitions and data**  
[`WilliamsSSE.Paper.Clearing.FilteredIso`](Paper/ClearingIntrinsic.lean#L20)  

<a id="claim-12-radical"></a>

### Section 12.3, rational radical · The Jacobson radical and the regular trace equations

[TeX line 5041](pdf/sse-decidability-identification.tex#L5041) · [Lean statements](Statements.lean#L1042) · **Direct**

The left-inverse criterion and the idempotent of a stable power identify the ordinary Jacobson radical in a finite-dimensional rational algebra. The proof computes the pairing matrix in a basis and gives a Boolean membership test on the integral structure constants and a rational row. It identifies the actual discarded ideal with that radical, proves that its power at the dimension of the algebra vanishes and verifies semisimplicity of the quotient.

**Theorems**  
[`WilliamsSSE.Order.stable`](Solutions/Sol_WilliamsSSE_direct.lean#L163) · [`WilliamsSSE.Order.isTrace`](Solutions/Sol_WilliamsSSE_direct.lean#L191) · [`WilliamsSSE.Order.Trace.radical`](Solutions/Sol_WilliamsSSE_direct.lean#L200) · [`WilliamsSSE.Order.quotient`](Solutions/Sol_WilliamsSSE_direct.lean#L250) · [`WilliamsSSE.Paper.RegularTrace.left_inverse`](Paper/TraceLeft.lean#L13)  
[`WilliamsSSE.Paper.RegularTrace.stable_idempotent`](Paper/TraceLeft.lean#L18) · [`WilliamsSSE.Paper.RegularTrace.in_radical`](Paper/TraceIdeal.lean#L16) · [`WilliamsSSE.Paper.RegularTrace.criterion`](Paper/TraceIdeal.lean#L30) · [`WilliamsSSE.Paper.RegularTrace.jacobson`](Paper/TraceIdeal.lean#L48) · [`WilliamsSSE.Paper.RegularTrace.semisimple`](Paper/TraceQuotientRing.lean#L13)  
[`WilliamsSSE.Paper.RegularTrace.quotient_semisimple`](Paper/TraceQuotientRing.lean#L23) · [`WilliamsSSE.Paper.RegularTrace.weighted`](Paper/TraceQuotientRing.lean#L32) · [`WilliamsSSE.Paper.RegularTrace.localized`](Paper/TraceQuotientRing.lean#L37) · [`WilliamsSSE.Paper.RegularTrace.reduction_semisimple`](Paper/TraceQuotientRing.lean#L46) · [`WilliamsSSE.Paper.RegularTrace.mult_eq`](Paper/TraceCoordinates.lean#L19)  
[`WilliamsSSE.Paper.RegularTrace.trace_eq`](Paper/TraceCoordinates.lean#L25) · [`WilliamsSSE.Paper.RegularTrace.gram_apply`](Paper/TraceCoordinates.lean#L30) · [`WilliamsSSE.Paper.RegularTrace.regular_row`](Paper/TraceCoordinates.lean#L35) · [`WilliamsSSE.Paper.RegularTrace.nullspace`](Paper/TraceNullspace.lean#L12) · [`WilliamsSSE.Paper.RegularTrace.descent`](Paper/TracePowers.lean#L15)  
[`WilliamsSSE.Paper.RegularTrace.height`](Paper/TracePowers.lean#L31) · [`WilliamsSSE.Paper.RegularTrace.vanishes`](Paper/TracePowers.lean#L45) · [`WilliamsSSE.Paper.RegularTrace.power`](Paper/TracePowers.lean#L55) · [`WilliamsSSE.Paper.RegularTrace.discard_eq`](Paper/TraceDiscard.lean#L16) · [`WilliamsSSE.Paper.RegularTrace.quotient_map`](Paper/TraceDiscard.lean#L23)  
[`WilliamsSSE.Paper.RegularTrace.quotient_equations`](Paper/TraceDiscard.lean#L27) · [`WilliamsSSE.Paper.RegularTrace.bounded_nil`](Paper/TraceDiscard.lean#L32) · [`WilliamsSSE.Paper.RegularTrace.quotient_ring`](Paper/TraceDiscard.lean#L36) · [`WilliamsSSE.Paper.RegularTrace.test_iff`](Paper/TraceArray.lean#L18) · [`WilliamsSSE.Paper.RegularTrace.table_eq`](Paper/TraceArray.lean#L29)  
[`WilliamsSSE.Paper.RegularTrace.effective`](Paper/TraceArray.lean#L36)  

**Definitions and data**  
[`WilliamsSSE.Order.regular`](Solutions/Sol_WilliamsSSE_direct.lean#L143) · [`WilliamsSSE.Order.Trace`](Solutions/Sol_WilliamsSSE_direct.lean#L186) · [`WilliamsSSE.Order.Reduction`](Solutions/Sol_WilliamsSSE_direct.lean#L226) · [`WilliamsSSE.Order.cut`](Solutions/Sol_WilliamsSSE_direct.lean#L232) · [`WilliamsSSE.Order.Perfect`](Solutions/Sol_WilliamsSSE_direct.lean#L315)  
[`WilliamsSSE.Paper.StableOrder.discard`](Paper/QuotientRadical.lean#L15) · [`WilliamsSSE.Paper.StableOrder.reduced`](Paper/QuotientRadical.lean#L18) · [`WilliamsSSE.Paper.Forms.IntegralAction.structureTable`](Paper/FormsGenerators.lean#L29) · [`WilliamsSSE.Paper.RegularTrace.row`](Paper/TraceCoordinates.lean#L12) · [`WilliamsSSE.Paper.RegularTrace.mult`](Paper/TraceCoordinates.lean#L14)  
[`WilliamsSSE.Paper.RegularTrace.gram`](Paper/TraceCoordinates.lean#L16) · [`WilliamsSSE.Paper.RegularTrace.test`](Paper/TraceArray.lean#L15)  

<a id="claim-12-2"></a>

### Lemma 12.2 · Localized left modules and generators as unit coordinates

[PDF p. 70](pdf/sse-decidability-identification.pdf#page=70) · [TeX line 5085](pdf/sse-decidability-identification.tex#L5085) · [Lean statements](Statements.lean#L1087) · **Direct**

The Boolean graph test is verified on the action tuples in integral bases of the two corners. The proof supplies the required bases and derives numerical input bounds from the order. The executable list of rational coordinate vectors represents generators in the original order basis. Right multipliers reverse matrix multiplication.

**Theorems**  
[`WilliamsSSE.Paper.OrderLocalization.fractions`](Paper/OrderFractions.lean#L37) · [`WilliamsSSE.Paper.OrderLocalization.mem_iff`](Paper/OrderFractions.lean#L64) · [`WilliamsSSE.Paper.OrderLocalization.corresponds`](Paper/OrderCorrespondence.lean#L41) · [`WilliamsSSE.Paper.OrderLocalization.mismatch`](Paper/OrderDecision.lean#L26) · [`WilliamsSSE.Paper.OrderLocalization.input`](Paper/OrderInputs.lean#L12)  
[`WilliamsSSE.Paper.OrderLocalization.basis_for`](Paper/OrderInputs.lean#L24) · [`WilliamsSSE.Paper.OrderLocalization.test`](Paper/OrderInputs.lean#L30) · [`WilliamsSSE.Paper.OrderLocalization.decision`](Paper/OrderDecision.lean#L33) · [`WilliamsSSE.Paper.Corner.generates`](Paper/CornerSearch.lean#L47) · [`WilliamsSSE.Paper.OrderLocalization.generators`](Paper/OrderRegular.lean#L35)  

**Definitions and data**  
[`WilliamsSSE.Paper.Address.choose`](Paper/AddressResources.lean#L15) · [`WilliamsSSE.Paper.OrderLocalization.units`](Paper/OrderLoopUnits.lean#L32) · [`WilliamsSSE.Paper.OrderLocalization.values`](Paper/OrderCodes.lean#L8)  

<a id="claim-12-3"></a>

### Lemma 12.3 · One finite list for all finite targets

[PDF p. 71](pdf/sse-decidability-identification.pdf#page=71) · [TeX line 5177](pdf/sse-decidability-identification.tex#L5177) · [Lean statements](Statements.lean#L1102) · **Direct**

The trace quotient and its integral section supply the finite coordinate data. The executable code concatenates all integral deviations from a bounded box, shifted by the identity, and lifts of quotient generators. Its inputs are independent of the target. The specification quantifies over every homomorphism to any finite group in Type.

**Theorems**  
[`WilliamsSSE.Paper.OrderLocalization.lift_unit`](Paper/OrderUnitLifts.lean#L21) · [`WilliamsSSE.Paper.Corner.returns`](Paper/CornerPeriod.lean#L39) · [`WilliamsSSE.Paper.Corner.Layers.generate`](Paper/CornerDense.lean#L46) · [`WilliamsSSE.Paper.Corner.universal`](Paper/CornerUniform.lean#L16) · [`WilliamsSSE.Paper.Corner.kernel_image`](Paper/CornerImages.lean#L19)  
[`WilliamsSSE.Paper.OrderLocalization.kernel`](Paper/OrderFiniteKernel.lean#L13) · [`WilliamsSSE.Paper.OrderLocalization.deviation_iff`](Paper/OrderDeviations.lean#L31) · [`WilliamsSSE.Paper.OrderLocalization.section_of_basis`](Paper/OrderSection.lean#L19) · [`WilliamsSSE.Paper.OrderLocalization.clears_vec`](Paper/OrderSection.lean#L36) · [`WilliamsSSE.Paper.OrderLocalization.lift_code`](Paper/OrderLiftCodes.lean#L31)  
[`WilliamsSSE.Paper.OrderLocalization.finite_spec`](Paper/OrderTargetIndependent.lean#L21) · [`WilliamsSSE.Paper.StableOrder.reduce_basis`](Paper/QuotientSized.lean#L31) · [`WilliamsSSE.Paper.StableOrder.vanish`](Paper/QuotientRadical.lean#L21) · [`WilliamsSSE.Paper.OrderLocalization.reduced_codes`](Paper/OrderReducedCodes.lean#L33) · [`WilliamsSSE.Paper.OrderLocalization.arbitrary`](Paper/OrderArbitrary.lean#L20)  

**Definitions and data**  
[`WilliamsSSE.Paper.OrderLocalization.AllImages`](Paper/OrderFiniteKernel.lean#L30) · [`WilliamsSSE.Paper.OrderLocalization.finiteCodes`](Paper/OrderFiniteCodes.lean#L25) · [`WilliamsSSE.Paper.OrderLocalization.result`](Paper/OrderReducedCodes.lean#L19)  

<a id="claim-12-4"></a>

### Lemma 12.4 · Additivity and independence for a localized lattice

[PDF p. 72](pdf/sse-decidability-identification.pdf#page=72) · [TeX line 5251](pdf/sse-decidability-identification.tex#L5251) · [Lean statements](Statements.lean#L1122) · **Direct**

A commuting rational automorphism only needs to preserve the localization. The subspace conditions require forward invariance. The localization lemma identifies the two stationary modules with the actual intersection and image.

**Theorems**  
[`WilliamsSSE.Paper.LatticeCharacter.exact_character`](Paper/LatticeExact.lean#L17) · [`WilliamsSSE.Paper.LatticeCharacter.finite_index`](Paper/LatticeIndex.lean#L39) · [`WilliamsSSE.Paper.LatticeCharacter.independent`](Paper/LatticeIndependent.lean#L40) · [`WilliamsSSE.Paper.LatticeCharacter.Admits.in_basis`](Paper/LatticeCharacter.lean#L39) · [`WilliamsSSE.Paper.LatticeCharacter.Admits.on_exact`](Paper/LatticeCharacter.lean#L29)  
[`WilliamsSSE.Paper.LatticeCharacter.stationary_stable`](Paper/LatticeStationaryStable.lean#L23) · [`WilliamsSSE.Paper.LatticeCharacter.stationary_localizations`](Paper/LatticeStationaryStable.lean#L28) · [`WilliamsSSE.Paper.LatticeCharacter.stationary_additive`](Paper/LatticeStationaryExact.lean#L12) · [`WilliamsSSE.Paper.LatticeCharacter.stationary_independent`](Paper/LatticeStationaryExact.lean#L31)  

<a id="claim-12-5"></a>

### Theorem 12.5 · The determinant on each generalized eigenspace

[PDF p. 74](pdf/sse-decidability-identification.pdf#page=74) · [TeX line 5345](pdf/sse-decidability-identification.tex#L5345) · [Lean statements](Statements.lean#L1133) · **Direct**

A list of eigenvalues meets each minimal-polynomial class once. The determinant is computed after extending scalars to the field of the chosen root. The proof includes admissibility, multiplicativity of the number field character and vanishing for unipotents. Torsion freeness over the integers follows from rational_free.

**Theorems**  
[`WilliamsSSE.Paper.LatticeCharacter.xi_read`](Paper/XiIntegral.lean#L47) · [`WilliamsSSE.Paper.Primary.exponent`](Paper/PrimaryRoot.lean#L18) · [`WilliamsSSE.Paper.LatticeCharacter.representatives_exist`](Paper/FieldRepresentatives.lean#L15) · [`WilliamsSSE.Paper.LatticeCharacter.Representatives.covers`](Paper/FieldChosen.lean#L42) · [`WilliamsSSE.Paper.LatticeCharacter.determinant_formula`](Paper/FieldRepresentatives.lean#L31)  
[`WilliamsSSE.Paper.LatticeCharacter.stationary_determinant`](Paper/FieldTheorem.lean#L15)  

**Definitions and data**  
[`WilliamsSSE.Paper.LatticeCharacter.Allowed`](Paper/XiScalar.lean#L29) · [`WilliamsSSE.Paper.LatticeCharacter.Clears`](Paper/XiScalar.lean#L24) · [`WilliamsSSE.Paper.LatticeCharacter.unitCharacter`](Paper/XiHom.lean#L36) · [`WilliamsSSE.Paper.Primary.space`](Paper/PrimaryFitting.lean#L14) · [`WilliamsSSE.Paper.Primary.offset`](Paper/PrimaryTensor.lean#L36)  
[`WilliamsSSE.Paper.Primary.primaryDet`](Paper/PrimaryField.lean#L19) · [`WilliamsSSE.Paper.LatticeCharacter.Eigen`](Paper/FieldEigen.lean#L17) · [`WilliamsSSE.Paper.LatticeCharacter.Representatives`](Paper/FieldChosen.lean#L34)  

<a id="section-13"></a>

## 13. The algorithm and its termination

<a id="claim-13-0"></a>

### Section 13 · Termination of the algorithm

[TeX line 5500](pdf/sse-decidability-identification.tex#L5500) · [Lean statements](Statements.lean#L1149) · **Direct**

The finite search is accompanied by the proof that it decides the original word relation. Primitive realization and arithmetic estimates have no external oracle assumptions. A second proof of totality simulates the fixed bit machine on the ordinary pair of matrix codes. A halted configuration is fixed by further steps. The simulation has an explicit primitive recursive bound, and its Boolean output is the value of the signed-table predicate. The subsequent search for a witnessing word uses computable minimization.

**Theorems**  
[`WilliamsSSE.Timing.primitive_realization`](Solutions/Sol_WilliamsSSE_direct.lean#L77517) · [`WilliamsSSE.parameters_suffice`](Solutions/Sol_WilliamsSSE_direct.lean#L77615) · [`solution`](Solutions/Sol_WilliamsSSE_direct.lean#L77627) · [`WilliamsSSE.Paper.Recognize.algorithm_iff`](Paper/OracleTotal.lean#L72) · [`WilliamsSSE.Paper.Recognize.solver`](Paper/OracleSolver.lean#L35)  
[`WilliamsSSE.Paper.Machine.Bit.BoundedRun.logarithm`](Paper/BoundedLog.lean#L14) · [`WilliamsSSE.Paper.Machine.Bit.BoundedRun.digits_primitive`](Paper/BoundedLog.lean#L28) · [`WilliamsSSE.Paper.Machine.Bit.BoundedRun.entries_eq`](Paper/BoundedEntries.lean#L27) · [`WilliamsSSE.Paper.Machine.Bit.BoundedRun.encode_eq`](Paper/BoundedEntries.lean#L34) · [`WilliamsSSE.Paper.Machine.Bit.BoundedRun.size_eq`](Paper/BoundedSize.lean#L13)  
[`WilliamsSSE.Paper.Machine.Bit.BoundedRun.input_primitive`](Paper/BoundedWrite.lean#L24) · [`WilliamsSSE.Paper.Machine.Bit.BoundedRun.bank_primitive`](Paper/BoundedBank.lean#L13) · [`WilliamsSSE.Paper.Machine.Bit.BoundedRun.change_slot`](Paper/BoundedBank.lean#L22) · [`WilliamsSSE.Paper.Machine.Bit.BoundedRun.gate`](Paper/BoundedControl.lean#L13) · [`WilliamsSSE.Paper.Machine.Bit.BoundedRun.table`](Paper/BoundedControl.lean#L26)  
[`WilliamsSSE.Paper.Machine.Bit.BoundedRun.evaluate`](Paper/BoundedIterate.lean#L19) · [`WilliamsSSE.Paper.Machine.Bit.BoundedRun.exact_run`](Paper/BoundedIterate.lean#L27) · [`WilliamsSSE.Paper.Machine.Bit.BoundedRun.limit_primitive`](Paper/BoundedLog.lean#L32) · [`WilliamsSSE.Paper.Machine.Bit.BoundedRun.primitive`](Paper/BoundedIterate.lean#L36) · [`WilliamsSSE.Paper.Machine.Bit.BoundedRun.realizes`](Paper/BoundedDecider.lean#L15)  
[`WilliamsSSE.Paper.Machine.Bit.BoundedRun.primitive_algorithm`](Paper/BoundedDecider.lean#L27) · [`WilliamsSSE.Paper.Machine.Bit.BoundedRun.primitive_decision`](Paper/BoundedDecider.lean#L31)  

**Definitions and data**  
[`WilliamsSSE.Paper.Machine.Bit.BoundedRun.next`](Paper/BoundedIterate.lean#L13) · [`WilliamsSSE.Paper.Machine.Bit.BoundedRun.run`](Paper/BoundedIterate.lean#L15) · [`WilliamsSSE.Paper.Machine.Bit.BoundedRun.answer`](Paper/BoundedIterate.lean#L17) · [`WilliamsSSE.Paper.Machine.Bit.BoundedRun.limit`](Paper/BoundedLog.lean#L30)  

<a id="section-14"></a>

## 14. Consequences and checks on the criterion

<a id="claim-14-1"></a>

### Corollary 14.1 · All periods and the original-time action

[PDF p. 77](pdf/sse-decidability-identification.pdf#page=77) · [TeX line 5602](pdf/sse-decidability-identification.tex#L5602) · [Lean statements](Statements.lean#L1177) · **Direct**

The lag criterion is transferred to ordered linear equivalences of the stationary direct limits. The quotient is by the subgroup of actual word actions.

**Theorems**  
[`WilliamsSSE.Paper.all_periods`](Paper/Periods.lean#L34) · [`WilliamsSSE.Paper.Stationary.all_ordered_realized`](Paper/OrderAut.lean#L45) · [`WilliamsSSE.Paper.Stationary.image_quotient`](Paper/OrderAut.lean#L80)  

**Definitions and data**  
[`WilliamsSSE.Paper.Stationary.automorphisms`](Paper/OrderAut.lean#L50)  

<a id="claim-14-2"></a>

### Corollary 14.2 · Deciding prescribed images of finitely many periodic points

[PDF p. 77](pdf/sse-decidability-identification.pdf#page=77) · [TeX line 5616](pdf/sse-decidability-identification.tex#L5616) · [Lean statements](Statements.lean#L1183) · **Direct**

The two Boolean tests take a list of pairs of nonempty repeating words with a specified phase. Repeated copies, different lengths, and competing assignments are allowed. A prescribed action can be given by signed images of the initial generators at one common level, in the inverse column direction. The algorithm checks whether they extend to an ordered isomorphism with these point images.

**Theorems**  
[`WilliamsSSE.Paper.Named.spells_iff`](Paper/NamedRepeats.lean#L48) · [`WilliamsSSE.Paper.Named.least_exact`](Paper/NamedReduce.lean#L48) · [`WilliamsSSE.Paper.Named.delayed_same`](Paper/NamedSignals.lean#L26) · [`WilliamsSSE.Paper.Named.mapsWord_iff`](Paper/NamedReading.lean#L23) · [`WilliamsSSE.Paper.Named.all_tables`](Paper/NamedTablePrice.lean#L31)  
[`WilliamsSSE.Paper.Named.agrees_iff`](Paper/NamedRequests.lean#L40) · [`WilliamsSSE.Paper.Named.tablePrice_eq`](Paper/NamedTablePrice.lean#L39) · [`WilliamsSSE.Paper.Named.all_lags`](Paper/NamedDense.lean#L37) · [`WilliamsSSE.Paper.Named.computes_group`](Paper/NamedTable.lean#L40) · [`WilliamsSSE.Paper.Named.occurs_iff`](Paper/NamedDetection.lean#L19)  
[`WilliamsSSE.Paper.Named.decide_variable`](Paper/NamedDecision.lean#L27) · [`WilliamsSSE.Paper.Named.decide_given`](Paper/NamedDecision.lean#L40) · [`WilliamsSSE.Paper.Named.representable`](Paper/NamedCertificate.lean#L40) · [`WilliamsSSE.Paper.Named.advance`](Paper/NamedGenerator.lean#L51) · [`WilliamsSSE.Paper.Named.forward_exists`](Paper/NamedBounds.lean#L37)  
[`WilliamsSSE.Paper.Named.decide_columns`](Paper/NamedColumns.lean#L27)  

**Definitions and data**  
[`WilliamsSSE.Paper.Named.Request`](Paper/NamedRequests.lean#L15) · [`WilliamsSSE.Paper.Named.reader`](Paper/NamedReader.lean#L24) · [`WilliamsSSE.Paper.Named.columns`](Paper/NamedColumns.lean#L18) · [`WilliamsSSE.Paper.Named.variableAction`](Paper/NamedChoice.lean#L17)  

<a id="claim-14-3"></a>

### Example 14.3 · Exchange of the two fixed points in the binary shift

[PDF p. 78](pdf/sse-decidability-identification.pdf#page=78) · [TeX line 5678](pdf/sse-decidability-identification.tex#L5678) · [Lean statements](Statements.lean#L1205) · **Direct**

The identity stationary action is obstructed. A labelled identity step complements the bits and the subsequent shift realizes the entire table through period two. The inverse column action is represented by the adjacency matrix at level zero.

**Theorems**  
[`WilliamsSSE.Paper.Decoration.Binary.fixed_count`](Paper/Binary.lean#L24) · [`WilliamsSSE.Paper.Decoration.Binary.alternating_count`](Paper/Binary.lean#L29) · [`WilliamsSSE.Paper.Decoration.Binary.price`](Paper/Binary.lean#L47) · [`WilliamsSSE.Paper.Decoration.Binary.nonzero`](Paper/Binary.lean#L66) · [`WilliamsSSE.Paper.Decoration.Binary.example_binary`](Paper/Binary.lean#L72)  
[`WilliamsSSE.Paper.Decoration.Binary.flips`](Paper/BinaryLabels.lean#L42) · [`WilliamsSSE.Paper.Decoration.Binary.identity_action`](Paper/BinaryLabels.lean#L38) · [`WilliamsSSE.Paper.Decoration.Binary.result_at`](Paper/BinaryAlternation.lean#L17) · [`WilliamsSSE.Paper.Decoration.Binary.alternates`](Paper/BinaryAlternation.lean#L23) · [`WilliamsSSE.Paper.Decoration.Binary.changes`](Paper/BinaryAlternation.lean#L42)  
[`WilliamsSSE.Paper.Decoration.Binary.restores`](Paper/BinaryAlternation.lean#L35) · [`WilliamsSSE.Paper.Decoration.Binary.explicit_word`](Paper/BinaryMatch.lean#L26)  

**Definitions and data**  
[`WilliamsSSE.Paper.Decoration.Binary.request`](Paper/Binary.lean#L37)  

<a id="claim-14-4"></a>

### Corollary 14.4 · Full shifts

[PDF p. 78](pdf/sse-decidability-identification.pdf#page=78) · [TeX line 5696](pdf/sse-decidability-identification.tex#L5696) · [Lean statements](Statements.lean#L1220) · **Direct**

The determinant is the reverse characteristic polynomial over the rationals. The original matrix may have transient states or order zero.

**Theorems**  
[`WilliamsSSE.Paper.sse_detP`](Paper/Full.lean#L21) · [`WilliamsSSE.Paper.recurrent_lag`](Paper/Full.lean#L56) · [`WilliamsSSE.Paper.recurrent_full`](Paper/Full.lean#L63) · [`WilliamsSSE.Paper.full_shift`](Paper/Full.lean#L78)  

**Definitions and data**  
[`WilliamsSSE.Paper.Spectrum.detP`](Paper/Spectrum.lean#L27)  

<a id="claim-14-5"></a>

### Corollary 14.5 · Two-state graphs and the prescribed Baker rectangle

[PDF p. 79](pdf/sse-decidability-identification.pdf#page=79) · [TeX line 5731](pdf/sse-decidability-identification.tex#L5731) · [Lean statements](Statements.lean#L1227) · **Direct**

The second matrix has arbitrary order in the two-state implication. In the family the forward product is exactly the stated rectangle multiplied by a nonnegative time power.

**Theorems**  
[`WilliamsSSE.Paper.two_tail`](Paper/Periods.lean#L119) · [`WilliamsSSE.Paper.two_state`](Paper/Periods.lean#L130) · [`WilliamsSSE.Paper.Baker.signed`](Paper/Baker.lean#L47) · [`WilliamsSSE.Paper.Baker.determinant`](Paper/Baker.lean#L52) · [`WilliamsSSE.Paper.Baker.forward`](Paper/Baker.lean#L61)  
[`WilliamsSSE.Paper.Baker.equivalent`](Paper/Baker.lean#L77)  

<a id="claim-14-6"></a>

### Corollary 14.6 · Sharp stopping levels

[PDF p. 79](pdf/sse-decidability-identification.pdf#page=79) · [TeX line 5758](pdf/sse-decidability-identification.tex#L5758) · [Lean statements](Statements.lean#L1235) · **Direct**

The explicit matrix has the specified primitive periods. The quotient by realized word actions is isomorphic to the full product of cyclic groups.

**Theorems**  
[`WilliamsSSE.Paper.Renewal.periods`](Paper/RenewalTail.lean#L52) · [`WilliamsSSE.Paper.Renewal.examples`](Paper/RenewalExample.lean#L17)  

**Definitions and data**  
[`WilliamsSSE.Paper.Renewal.exampleAt`](Paper/RenewalExample.lean#L12)  

<a id="section-15"></a>

## 15. Counting the strong classes inside a shift equivalence class

<a id="claim-15-1"></a>

### Theorem 15.1 · Counting strong classes and computing the affine action

[PDF p. 81](pdf/sse-decidability-identification.pdf#page=81) · [TeX line 5862](pdf/sse-decidability-identification.tex#L5862) · [Lean statements](Statements.lean#L1240) · **Direct**

There are total computable functions on the original matrix codes for the length and the representative list, and for a numbered permutation table with a compatible abelian group law. The affine calculation allows the empty recurrent graph. The chosen law need not be unique. The primitive formula uses the relative kernel and the image of the full ordered group. For component arrows with matching cutoffs, the quotient identification fixes the periodic vectors. The cocycle and its affine action are expressed on the product of the actual character groups.

**Theorems**  
[`WilliamsSSE.Paper.Partners.finite_bound`](Paper/PartnerFinite.lean#L31) · [`WilliamsSSE.Paper.Named.orderedImage_iff`](Paper/NamedIntrinsic.lean#L18) · [`WilliamsSSE.Paper.Named.intrinsic_index`](Paper/NamedIntrinsic.lean#L30) · [`WilliamsSSE.Paper.Joint.phase_test`](Paper/JointPhase.lean#L40) · [`WilliamsSSE.Paper.Joint.parts`](Paper/JointGrades.lean#L36)  
[`WilliamsSSE.Paper.Joint.extend_all`](Paper/JointLower.lean#L34) · [`WilliamsSSE.Paper.Joint.Classifier.orbits`](Paper/JointOrbit.lean#L24) · [`WilliamsSSE.Paper.Listing.total_exact`](Paper/ListingProduct.lean#L50) · [`WilliamsSSE.Paper.Listing.roster`](Paper/ListingRoster.lean#L60) · [`WilliamsSSE.Paper.Listing.representatives`](Paper/ListingAlgorithm.lean#L72)  
[`WilliamsSSE.Paper.SelfAction.views_iff`](Paper/SelfPermutation.lean#L30) · [`WilliamsSSE.Paper.SelfAction.distinguish`](Paper/SelfImage.lean#L36) · [`WilliamsSSE.Paper.SelfAction.bounded`](Paper/SelfRepresentative.lean#L22) · [`WilliamsSSE.Paper.SelfAction.boxed`](Paper/SelfRepresentative.lean#L35) · [`WilliamsSSE.Paper.SelfAction.compute`](Paper/SelfReport.lean#L37)  
[`WilliamsSSE.Paper.SelfAction.orbit_iff`](Paper/SelfOrbits.lean#L22) · [`WilliamsSSE.Paper.SelfAction.orbit_count`](Paper/SelfOrbits.lean#L45) · [`WilliamsSSE.Paper.AffineLabels.translates`](Paper/AffineTranslate.lean#L31) · [`WilliamsSSE.Paper.AffineLabels.align`](Paper/AffineTime.lean#L27) · [`WilliamsSSE.Paper.AffineLabels.return_preserves`](Paper/AffineIrreducible.lean#L15)  
[`WilliamsSSE.Paper.AffineLabels.restrict_pre`](Paper/AffinePart.lean#L23) · [`WilliamsSSE.Paper.AffineLabels.product_preserves`](Paper/AffineWhole.lean#L16) · [`WilliamsSSE.Paper.AffineLabels.affine`](Paper/AffineLinear.lean#L37) · [`WilliamsSSE.Paper.AffineLabels.compatible_affine`](Paper/AffineTable.lean#L49) · [`WilliamsSSE.Paper.AffineLabels.affine_table`](Paper/AffineAlgorithm.lean#L56)  
[`WilliamsSSE.Paper.ReturnLabels.group_eq`](Paper/ReturnPull.lean#L14) · [`WilliamsSSE.Paper.ReturnLabels.along_mk`](Paper/ReturnPull.lean#L24) · [`WilliamsSSE.Paper.ReturnLabels.along_comp`](Paper/ReturnPull.lean#L27) · [`WilliamsSSE.Paper.ReturnLabels.value_comp`](Paper/ReturnPull.lean#L35) · [`WilliamsSSE.Paper.ReturnLabels.pull_at`](Paper/ReturnFamily.lean#L47)  
[`WilliamsSSE.Paper.ReturnLabels.pull_comp`](Paper/ReturnAffine.lean#L14) · [`WilliamsSSE.Paper.ReturnLabels.cocycle`](Paper/ReturnAffine.lean#L20) · [`WilliamsSSE.Paper.ReturnLabels.linear_part`](Paper/ReturnAffine.lean#L31) · [`WilliamsSSE.Paper.ReturnLabels.translate_comp`](Paper/ReturnAffine.lean#L36)  

**Definitions and data**  
[`WilliamsSSE.Paper.Joint.classify`](Paper/JointProduct.lean#L27) · [`WilliamsSSE.Paper.Joint.Classifier.actionGroup`](Paper/JointAction.lean#L56) · [`WilliamsSSE.Paper.ReturnLabels.along`](Paper/ReturnPull.lean#L20) · [`WilliamsSSE.Paper.ReturnLabels.Data`](Paper/ReturnFamily.lean#L16) · [`WilliamsSSE.Paper.ReturnLabels.Data.Label`](Paper/ReturnFamily.lean#L21)  
[`WilliamsSSE.Paper.ReturnLabels.Matching`](Paper/ReturnFamily.lean#L25) · [`WilliamsSSE.Paper.ReturnLabels.Matching.next`](Paper/ReturnFamily.lean#L32) · [`WilliamsSSE.Paper.ReturnLabels.beta`](Paper/ReturnFamily.lean#L37) · [`WilliamsSSE.Paper.ReturnLabels.pull`](Paper/ReturnFamily.lean#L40) · [`WilliamsSSE.Paper.ReturnLabels.translate`](Paper/ReturnAffine.lean#L25)  

<a id="claim-15-2"></a>

### Lemma 15.2 · Every obstruction class occurs

[PDF p. 81](pdf/sse-decidability-identification.pdf#page=81) · [TeX line 5913](pdf/sse-decidability-identification.tex#L5913) · [Lean statements](Statements.lean#L1286) · **Direct**

The final theorem is onto the relative quotient itself at every positive cutoff above the missing periods. The ordered map in the formalization is the inverse column map. The class uses the negative of its character.

**Theorems**  
[`WilliamsSSE.Paper.Saturation.BoundedLift.rotation`](Paper/SaturationRot.lean#L26) · [`WilliamsSSE.Paper.Saturation.BoundedLift.digits`](Paper/SaturationRot.lean#L47) · [`WilliamsSSE.Paper.Saturation.small`](Paper/SaturationSmall.lean#L24) · [`WilliamsSSE.Paper.Saturation.perturb`](Paper/SaturationSafe.lean#L47) · [`WilliamsSSE.Paper.Saturation.restore_cut`](Paper/SaturationEdges.lean#L39)  
[`WilliamsSSE.Paper.Saturation.positive`](Paper/SaturationRealize.lean#L21) · [`WilliamsSSE.Paper.Saturation.realizes_lift`](Paper/SaturationValue.lean#L22) · [`WilliamsSSE.Paper.Saturation.realize`](Paper/SaturationRealize.lean#L35) · [`WilliamsSSE.Paper.Saturation.saturated`](Paper/SaturationRealize.lean#L47) · [`WilliamsSSE.Paper.Named.intrinsic_onto`](Paper/NamedOnto.lean#L14)  

<a id="section-16"></a>

## 16. An exact factorial example

<a id="claim-16-0"></a>

### Equation (16.1) · The two indices and the missing periods

[PDF p. 86](pdf/sse-decidability-identification.pdf#page=86) · [TeX line 6230](pdf/sse-decidability-identification.tex#L6230) · [Lean statements](Statements.lean#L1298) · **Direct**

The realized subgroup consists exactly of ordered actions induced by words. The equality uses the quotient of the relative kernel. The filtered product omits period one, and both extreme distributions occur. The introduction's divisibility assertion follows by a group homomorphism forgetting all coordinates at realized periods. Its kernel lies in the periodic subgroup. The executable product lists precisely the missing least periods greater than one.

**Theorems**  
[`WilliamsSSE.Paper.SplitIndex.word_iff`](Paper/IndexProduct.lean#L27) · [`WilliamsSSE.Paper.SplitIndex.classes`](Paper/IndexProduct.lean#L15) · [`WilliamsSSE.Paper.SplitIndex.product`](Paper/IndexProduct.lean#L34) · [`WilliamsSSE.Paper.SplitIndex.holes_eq`](Paper/IndexFormula.lean#L16) · [`WilliamsSSE.Paper.SplitIndex.formula`](Paper/IndexFormula.lean#L28)  
[`WilliamsSSE.Paper.SplitIndex.renewal`](Paper/IndexExtremes.lean#L14) · [`WilliamsSSE.Paper.SplitIndex.opposite`](Paper/IndexExtremes.lean#L33) · [`WilliamsSSE.Paper.SplitIndex.missing_card`](Paper/IndexRestriction.lean#L22) · [`WilliamsSSE.Paper.SplitIndex.projection_onto`](Paper/IndexRestriction.lean#L28) · [`WilliamsSSE.Paper.SplitIndex.ker_missing`](Paper/IndexRestriction.lean#L36)  
[`WilliamsSSE.Paper.SplitIndex.index_missing`](Paper/IndexDivisor.lean#L14) · [`WilliamsSSE.Paper.SplitIndex.missing_divides`](Paper/IndexDivisor.lean#L21) · [`WilliamsSSE.Paper.SplitIndex.factorial_divisible`](Paper/IndexDivisor.lean#L26) · [`WilliamsSSE.Paper.SplitIndex.product_divides`](Paper/IndexDivisor.lean#L37) · [`WilliamsSSE.Paper.SplitIndex.classes_divide`](Paper/IndexDivisor.lean#L43)  
[`WilliamsSSE.Paper.SplitIndex.list_eq`](Paper/IndexComputed.lean#L22) · [`WilliamsSSE.Paper.SplitIndex.detects`](Paper/IndexComputed.lean#L26) · [`WilliamsSSE.Paper.SplitIndex.computed_product`](Paper/IndexComputed.lean#L52) · [`WilliamsSSE.Paper.SplitIndex.large_nontrivial`](Paper/IndexPerron.lean#L17) · [`WilliamsSSE.Paper.SplitIndex.introduction`](Paper/IndexPerron.lean#L29)  

**Definitions and data**  
[`WilliamsSSE.Paper.SplitIndex.subgroup`](Paper/IndexProduct.lean#L24) · [`WilliamsSSE.Paper.SplitIndex.MissingGroup`](Paper/IndexRestriction.lean#L14) · [`WilliamsSSE.Paper.SplitIndex.projectMissing`](Paper/IndexRestriction.lean#L17) · [`WilliamsSSE.Paper.SplitIndex.missingList`](Paper/IndexComputed.lean#L17) · [`WilliamsSSE.Paper.SplitIndex.missingProduct`](Paper/IndexComputed.lean#L20)  

<a id="claim-16-1"></a>

### Lemma 16.1 · Dilation at a common multiple

[PDF p. 86](pdf/sse-decidability-identification.pdf#page=86) · [TeX line 6253](pdf/sse-decidability-identification.tex#L6253) · [Lean statements](Statements.lean#L1325) · **Direct**

The lcm is taken over the interval from one to the level. Coefficient divisibility gives the required polynomial factorization. The vanishing result also holds for every common multiple and every compatible integral matrix presentation.

**Theorems**  
[`WilliamsSSE.Paper.Dilation.all_zero`](Paper/DilationAll.lean#L20) · [`WilliamsSSE.Paper.Dilation.kills`](Paper/DilationAll.lean#L47) · [`WilliamsSSE.Paper.Theta.multiple`](Paper/ThetaLcm.lean#L17) · [`WilliamsSSE.Paper.Theta.coefficientwise`](Paper/ThetaLcm.lean#L20) · [`WilliamsSSE.Paper.Theta.lcm_zero`](Paper/ThetaLcm.lean#L37)  
[`WilliamsSSE.Paper.Dilation.Scalar.pull`](Paper/DilationUnit.lean#L25) · [`WilliamsSSE.Paper.Dilation.Scalar.lift_zero`](Paper/DilationUnit.lean#L45) · [`WilliamsSSE.Paper.Dilation.Scalar.scalar`](Paper/DilationUnit.lean#L63) · [`WilliamsSSE.Paper.Theta.lcm_character`](Paper/ThetaLcm.lean#L41)  

**Definitions and data**  
[`WilliamsSSE.Paper.Dilation.Multiple`](Paper/DilationAll.lean#L18) · [`WilliamsSSE.Paper.Theta.common`](Paper/ThetaLcm.lean#L15) · [`WilliamsSSE.Paper.Dilation.Scalar.quotientEquiv`](Paper/DilationCyclic.lean#L70)  

<a id="claim-16-2"></a>

### Proposition 16.2 · Sharp annihilator of a primary component

[PDF p. 87](pdf/sse-decidability-identification.pdf#page=87) · [TeX line 6298](pdf/sse-decidability-identification.tex#L6298) · [Lean statements](Statements.lean#L1339) · **Direct**

The predicate quantifies over elements killed by a power of the prime. The equivalence holds for every natural substitution coefficient, including zero.

**Theorems**  
[`WilliamsSSE.Paper.Dilation.action_spec`](Paper/DilationAction.lean#L35) · [`WilliamsSSE.Paper.Dilation.criterion`](Paper/DilationCriterion.lean#L41) · [`WilliamsSSE.Paper.Dilation.phase_formula`](Paper/DilationPhase.lean#L45) · [`WilliamsSSE.Paper.Dilation.single_exchange`](Paper/DilationPairs.lean#L64) · [`WilliamsSSE.Paper.Dilation.twice_two`](Paper/DilationFour.lean#L28)  
[`WilliamsSSE.Paper.Dilation.top`](Paper/DilationTop.lean#L39) · [`WilliamsSSE.Paper.Dilation.necessary_four`](Paper/DilationFour.lean#L54) · [`WilliamsSSE.Paper.Dilation.sharp`](Paper/DilationCriterion.lean#L60)  

**Definitions and data**  
[`WilliamsSSE.Paper.Dilation.sigma`](Paper/DilationScale.lean#L59) · [`WilliamsSSE.Paper.Dilation.Annihilates`](Paper/DilationCriterion.lean#L38) · [`WilliamsSSE.Paper.Dilation.rotations`](Paper/DilationColour.lean#L52) · [`WilliamsSSE.Paper.Dilation.weight`](Paper/DilationCriterion.lean#L58)  

<a id="claim-16-3"></a>

### Corollary 16.3 · Divisibility of the characteristic determinant

[PDF p. 88](pdf/sse-decidability-identification.pdf#page=88) · [TeX line 6368](pdf/sse-decidability-identification.tex#L6368) · [Lean statements](Statements.lean#L1353) · **Direct**

Vanishing of the primary component means annihilation by an integer coprime to the prime. The theorem treats signed stationary automorphisms, and the sharpness witnesses have order one.

**Theorems**  
[`WilliamsSSE.Paper.Spectral.spectral_zero`](Paper/SpectralZero.lean#L35) · [`WilliamsSSE.Paper.Spectral.first_sharp`](Paper/SpectralPrime.lean#L42) · [`WilliamsSSE.Paper.Spectral.four_sharp`](Paper/SpectralDetect.lean#L37) · [`WilliamsSSE.Paper.Spectral.spectral_sharp`](Paper/SpectralSharp.lean#L17)  

**Definitions and data**  
[`WilliamsSSE.Paper.Dilation.away`](Paper/DilationAway.lean#L16)  

<a id="claim-16-4"></a>

### Proposition 16.4 · A uniform construction of all factorially many classes

[PDF p. 89](pdf/sse-decidability-identification.pdf#page=89) · [TeX line 6445](pdf/sse-decidability-identification.tex#L6445) · [Lean statements](Statements.lean#L1360) · **Direct**

A legal label consists of the level and exactly one canonical residue at each period from two to that level. The matrix algorithm writes the order and every binary entry in row order on a fixed bit machine. Both level and binary-length time bounds include the output. The sign conversion occurs when translating a label to the internal rotation vector. On the one-way binary input with initially blank work tapes the first tape contains every bit of the packed matrix. Local time bounds hold both in the level and in the actual stream length.

**Theorems**  
[`WilliamsSSE.Paper.Factorial.family`](Paper/FactorFamily.lean#L54) · [`WilliamsSSE.Paper.Factorial.exhaustive`](Paper/FactorFamily.lean#L42) · [`WilliamsSSE.Paper.Factorial.euler`](Paper/FactorEuler.lean#L36) · [`WilliamsSSE.Paper.Factorial.x_price`](Paper/FactorParameters.lean#L27) · [`WilliamsSSE.Paper.Factorial.pair_size`](Paper/FactorLift.lean#L58)  
[`WilliamsSSE.Paper.Factorial.first_eq`](Paper/FactorDiag.lean#L21) · [`WilliamsSSE.Paper.Factorial.triple_lift`](Paper/FactorThree.lean#L28) · [`WilliamsSSE.Paper.Factorial.triple_high`](Paper/FactorThree.lean#L34) · [`WilliamsSSE.Paper.Factorial.zero_triple`](Paper/FactorEmpty.lean#L46) · [`WilliamsSSE.Paper.Factorial.all_size`](Paper/FactorThree.lean#L47)  
[`WilliamsSSE.Paper.Factorial.rate_size`](Paper/FactorBits.lean#L30) · [`WilliamsSSE.Paper.Factorial.weight_size`](Paper/FactorBits.lean#L37) · [`WilliamsSSE.Paper.Factorial.many_size`](Paper/FactorBits.lean#L57) · [`WilliamsSSE.Paper.Factorial.scalar`](Paper/FactorIndex.lean#L51) · [`WilliamsSSE.Paper.Factorial.numbered_lag`](Paper/FactorSeparate.lean#L55)  
[`WilliamsSSE.Paper.SplitIndex.opposite`](Paper/IndexExtremes.lean#L33) · [`WilliamsSSE.Paper.Fast.Materialize.Through.iterate`](Paper/LabelTable.lean#L34) · [`WilliamsSSE.Paper.Fast.Materialize.triple`](Paper/LabelTriple.lean#L26) · [`WilliamsSSE.Paper.Fast.Materialize.construct`](Paper/LabelWrite.lean#L31) · [`WilliamsSSE.Paper.Fast.Materialize.input_injective`](Paper/LabelInput.lean#L40)  
[`WilliamsSSE.Paper.Fast.Materialize.bit_bounds`](Paper/LabelBytes.lean#L31) · [`WilliamsSSE.Paper.Fast.Materialize.bit_time`](Paper/LabelDecode.lean#L45) · [`WilliamsSSE.Paper.Fast.Materialize.Label.time`](Paper/LabelDomain.lean#L47) · [`WilliamsSSE.Paper.Fast.Materialize.Label.specification`](Paper/LabelFamily.lean#L26) · [`WilliamsSSE.Paper.Fast.Materialize.Label.unique`](Paper/LabelFamily.lean#L32)  
[`WilliamsSSE.Paper.Fast.Materialize.Label.stream_bound`](Paper/LocalBinaryLabel.lean#L13) · [`WilliamsSSE.Paper.Fast.Materialize.Label.local_level`](Paper/LocalBinaryLabel.lean#L22) · [`WilliamsSSE.Paper.Fast.Materialize.Label.local_bits`](Paper/LocalBinaryLabel.lean#L26)  

**Definitions and data**  
[`WilliamsSSE.Paper.Factorial.forward`](Paper/FactorSeparate.lean#L52) · [`WilliamsSSE.Paper.Factorial.representative`](Paper/FactorSeparate.lean#L48) · [`WilliamsSSE.Paper.Fast.Materialize.Label.code`](Paper/LabelDomain.lean#L33)  

<a id="claim-16-product"></a>

### Equation (16.2) · Self-character of a product of cyclic factors

[PDF p. 91](pdf/sse-decidability-identification.pdf#page=91) · [TeX line 6655](pdf/sse-decidability-identification.tex#L6655) · [Lean statements](Statements.lean#L1393) · **Direct**

The finite product identity allows equal and non-comaximal factors. It uses the same multiplier polynomial on each quotient. The empty family has character zero.

**Theorems**  
[`WilliamsSSE.Paper.Theta.chart_exists`](Paper/ThetaScalar.lean#L21) · [`WilliamsSSE.Paper.Theta.value`](Paper/ThetaScalar.lean#L36) · [`WilliamsSSE.Paper.Theta.relative_product`](Paper/ThetaFactorization.lean#L17) · [`WilliamsSSE.Paper.Theta.product`](Paper/ThetaFactorization.lean#L32) · [`WilliamsSSE.Paper.Theta.power`](Paper/ThetaPower.lean#L49)  
[`WilliamsSSE.Paper.Theta.product_sum`](Paper/ThetaMany.lean#L26)  

**Definitions and data**  
[`WilliamsSSE.Paper.Theta.theta`](Paper/ThetaScalar.lean#L28) · [`WilliamsSSE.Paper.Theta.Invertible`](Paper/ThetaPower.lean#L15)  

<a id="claim-16-5"></a>

### Example 16.5 · The primitive pair of orders nine and twenty-seven

[PDF p. 92](pdf/sse-decidability-identification.pdf#page=92) · [TeX line 6718](pdf/sse-decidability-identification.tex#L6718) · [Lean statements](Statements.lean#L1403) · **Direct**

The table and polynomial factorization, vanishing self-action, two classes, lag eighteen and failure of strong equivalence concern the specified first-row companions.

**Theorems**  
[`WilliamsSSE.Paper.SmallGraphs.nine_factor`](Paper/SmallLists.lean#L34) · [`WilliamsSSE.Paper.SmallGraphs.quartic_evaluation`](Paper/SmallEvaluate.lean#L28) · [`WilliamsSSE.Paper.SmallGraphs.quartic_unit`](Paper/SmallEvaluate.lean#L36) · [`WilliamsSSE.Paper.SmallGraphs.nine_product`](Paper/SmallRoots.lean#L67) · [`WilliamsSSE.Paper.SmallGraphs.height_nine`](Paper/SmallHeights.lean#L25)  
[`WilliamsSSE.Paper.SmallGraphs.odd9_support`](Paper/SmallOdd9.lean#L32) · [`WilliamsSSE.Paper.SmallGraphs.odd_label`](Paper/SmallLabels.lean#L45) · [`WilliamsSSE.Paper.SmallGraphs.odd9`](Paper/SmallOdd9.lean#L28) · [`WilliamsSSE.Paper.SmallGraphs.nine_base`](Paper/SmallIndex.lean#L69) · [`WilliamsSSE.Paper.SmallGraphs.Data.action`](Paper/SmallIndex.lean#L40)  
[`WilliamsSSE.Paper.SmallGraphs.short_nine`](Paper/SmallCounts.lean#L23) · [`WilliamsSSE.Paper.SmallGraphs.group9`](Paper/SmallThird.lean#L82) · [`WilliamsSSE.Paper.SmallGraphs.nine_size`](Paper/SmallCounts.lean#L31) · [`WilliamsSSE.Paper.SmallGraphs.nine_result`](Paper/SmallNine.lean#L44)  

**Definitions and data**  
[`WilliamsSSE.Paper.SmallGraphs.nine`](Paper/SmallLists.lean#L28)  

<a id="claim-16-6"></a>

### Example 16.6 · Three classes at period three

[PDF p. 93](pdf/sse-decidability-identification.pdf#page=93) · [TeX line 6755](pdf/sse-decidability-identification.tex#L6755) · [Lean statements](Statements.lean#L1420) · **Direct**

The 84 points of least period two form 42 orbits. The quotient is the third cyclic coordinate. The three companion matrices have lag twenty to the common endpoint. Separation and exhaustion are both proved.

**Theorems**  
[`WilliamsSSE.Paper.SmallGraphs.ten_factor`](Paper/SmallLists.lean#L38) · [`WilliamsSSE.Paper.SmallGraphs.cubic_evaluation`](Paper/SmallEvaluate.lean#L32) · [`WilliamsSSE.Paper.SmallGraphs.cubic_nonunit`](Paper/SmallEvaluate.lean#L41) · [`WilliamsSSE.Paper.SmallGraphs.ten_product`](Paper/SmallRoots.lean#L74) · [`WilliamsSSE.Paper.SmallGraphs.ten_inverse`](Paper/SmallRoots.lean#L81)  
[`WilliamsSSE.Paper.SmallGraphs.height_ten`](Paper/SmallHeights.lean#L29) · [`WilliamsSSE.Paper.SmallGraphs.reverse_words`](Paper/SmallHeights.lean#L34) · [`WilliamsSSE.Paper.SmallGraphs.plus10_support`](Paper/SmallPlus10.lean#L32) · [`WilliamsSSE.Paper.SmallGraphs.minus10_support`](Paper/SmallMinus10.lean#L32) · [`WilliamsSSE.Paper.SmallGraphs.plus_label`](Paper/SmallLabels.lean#L58)  
[`WilliamsSSE.Paper.SmallGraphs.minus_label`](Paper/SmallLabels.lean#L66) · [`WilliamsSSE.Paper.SmallGraphs.digit_charge`](Paper/SmallTen.lean#L42) · [`WilliamsSSE.Paper.SmallGraphs.cycles`](Paper/SmallCounts.lean#L12) · [`WilliamsSSE.Paper.SmallGraphs.third_quotient`](Paper/SmallCounts.lean#L17) · [`WilliamsSSE.Paper.SmallGraphs.Data.action`](Paper/SmallIndex.lean#L40)  
[`WilliamsSSE.Paper.SmallGraphs.ten_result`](Paper/SmallTen.lean#L75)  

**Definitions and data**  
[`WilliamsSSE.Paper.SmallGraphs.ten`](Paper/SmallLists.lean#L29)  

<a id="section-17"></a>

## 17. An explicit lattice algorithm

<a id="claim-17-1"></a>

### Proposition 17.1 · Finite classes, isomorphisms and automorphism generators over an order

[PDF p. 94](pdf/sse-decidability-identification.pdf#page=94) · [TeX line 6828](pdf/sse-decidability-identification.tex#L6828) · [Lean statements](Statements.lean#L1439) · **Direct**

For a subring with an integral basis of a semisimple rational algebra, any left module with a finite integral basis is covered. The algorithm takes the multiplication table bound and the action tuples. It returns inverse coordinate matrices. The finite generator list spans exactly the automorphisms under multiplication. The family bound permits abelian rank zero.

**Theorems**  
[`WilliamsSSE.Paper.Forms.semisimple`](Paper/FormsModules.lean#L36) · [`WilliamsSSE.Paper.Forms.covered`](Paper/FormsModules.lean#L26) · [`WilliamsSSE.Paper.Forms.classes`](Paper/FormsSolver.lean#L53) · [`WilliamsSSE.Paper.Forms.witness`](Paper/FormsSolver.lean#L38) · [`WilliamsSSE.Paper.Forms.isomorphism`](Paper/FormsSolver.lean#L40)  
[`WilliamsSSE.Paper.Forms.automorphisms`](Paper/FormsSolver.lean#L46) · [`WilliamsSSE.Paper.Forms.total_bits`](Paper/FormsGraph.lean#L43) · [`WilliamsSSE.Paper.Forms.IntegralAction.products`](Paper/FormsGenerators.lean#L38) · [`WilliamsSSE.Paper.Forms.IntegralAction.lift_at`](Paper/FormsExtend.lean#L45) · [`WilliamsSSE.Paper.Forms.IntegralAction.uniform`](Paper/FormsActionCover.lean#L45)  
[`WilliamsSSE.Paper.Forms.IntegralAction.classification`](Paper/FormsIntertwine.lean#L53) · [`WilliamsSSE.Paper.Forms.IntegralAction.decide`](Paper/FormsIntegralSolver.lean#L16) · [`WilliamsSSE.Paper.Forms.IntegralAction.returns`](Paper/FormsIntegralSolver.lean#L23) · [`WilliamsSSE.Paper.Forms.IntegralAction.generators`](Paper/FormsIntegralSolver.lean#L27) · [`WilliamsSSE.Paper.Forms.IntegralAction.finite_family`](Paper/FormsFiniteness.lean#L12)  

**Definitions and data**  
[`WilliamsSSE.Paper.Forms.Integral`](Paper/FormsBasis.lean#L31) · [`WilliamsSSE.Paper.Forms.ProductBound`](Paper/FormsOrder.lean#L34) · [`WilliamsSSE.Paper.Forms.findIso`](Paper/FormsSolver.lean#L30) · [`WilliamsSSE.Paper.Forms.generateAut`](Paper/FormsSolver.lean#L33) · [`WilliamsSSE.Paper.Forms.IntegralAction.input`](Paper/FormsEquivariant.lean#L18)  

<a id="section-18"></a>

## 18. An alternative test by sign-gyration

<a id="claim-18-words"></a>

### Section 18.1 · Existence for signed stationary actions

[TeX line 7081](pdf/sse-decidability-identification.tex#L7081) · [Lean statements](Statements.lean#L1461) · **Direct**

The integral version uses two marked presentations in one module. Product and time are both recorded. A prescribed isomorphism identifies the two modules. The nonnegative endpoint version gives the forward column convention. A lag presentation supplies both rectangles and the level of the one describing the inverse column map. Every stationary isomorphism admits a code. The search uses signed factorizations and removes the shift contribution.

**Theorems**  
[`WilliamsSSE.Signed.integral`](Solutions/Sol_WilliamsSSE_direct.lean#L3095) · [`WilliamsSSE.Bridge.charge_exists`](Solutions/Sol_WilliamsSSE_direct.lean#L61383) · [`WilliamsSSE.Paper.Forward.signed_integral`](Paper/ForwardIndependence.lean#L23) · [`WilliamsSSE.Paper.Stationary.StationaryIso.word`](Paper/SignedLag.lean#L77) · [`WilliamsSSE.Paper.Forward.signed`](Paper/ForwardVector.lean#L44)  
[`WilliamsSSE.Paper.CharacterAlgorithm.valid_prim`](Paper/CharacterValidation.lean#L19) · [`WilliamsSSE.Paper.CharacterAlgorithm.pack_valid`](Paper/CharacterCoverage.lean#L19) · [`WilliamsSSE.Paper.CharacterAlgorithm.covers`](Paper/CharacterCoverage.lean#L25) · [`WilliamsSSE.Paper.CharacterAlgorithm.enumerable`](Paper/CharacterCandidate.lean#L19) · [`WilliamsSSE.Paper.CharacterAlgorithm.inhabited`](Paper/CharacterCandidate.lean#L30)  
[`WilliamsSSE.Paper.CharacterAlgorithm.chooseCandidate`](Paper/CharacterCandidate.lean#L38) · [`WilliamsSSE.Paper.CharacterAlgorithm.projected`](Paper/CharacterMap.lean#L20) · [`WilliamsSSE.Paper.CharacterAlgorithm.project_time`](Paper/CharacterMap.lean#L30) · [`WilliamsSSE.Paper.CharacterAlgorithm.independent`](Paper/CharacterIndependence.lean#L17) · [`WilliamsSSE.Paper.CharacterAlgorithm.correct`](Paper/CharacterIndependence.lean#L33)  
[`WilliamsSSE.Paper.CharacterAlgorithm.compute`](Paper/CharacterComputation.lean#L30)  

**Definitions and data**  
[`WilliamsSSE.Bridge.Model`](Solutions/Sol_WilliamsSSE_direct.lean#L60300) · [`WilliamsSSE.Bridge.Charge`](Solutions/Sol_WilliamsSSE_direct.lean#L61250) · [`WilliamsSSE.Paper.CharacterAlgorithm.Presentation`](Paper/CharacterData.lean#L15) · [`WilliamsSSE.Paper.CharacterAlgorithm.Valid`](Paper/CharacterData.lean#L28) · [`WilliamsSSE.Paper.CharacterAlgorithm.pack`](Paper/CharacterCoverage.lean#L16)  
[`WilliamsSSE.Paper.CharacterAlgorithm.Candidate`](Paper/CharacterCandidate.lean#L13) · [`WilliamsSSE.Paper.CharacterAlgorithm.project`](Paper/CharacterMap.lean#L17)  

<a id="claim-18-sums"></a>

### Section 18.2 · Finite sign and rotation sums, periodicity and interpolation

[TeX line 7111](pdf/sse-decidability-identification.tex#L7111) · [Lean statements](Statements.lean#L1486) · **Direct**

The sign rule is recursive in doubling the orbit length. Coordinate j in the interpolation code is the slot for period j + 1. The interpolation theorem allows an arbitrary table agreeing on the finite grid. The coordinate formula sums the inversion parities at all divisors obtained by halving. Its odd-period reduction includes the trivial first coordinate. For a fixed program, a primitive-recursive width and a primitive-recursive feed, the clipped interpreter is primitive recursive. Each table is replaced by an explicit finite row using the support lemma. The signed degree-j edge sum on two arbitrary signed rectangle codes is primitive recursive, uniformly in the dimensions and j.

**Theorems**  
[`WilliamsSSE.Periods.Plan.value_comp`](Solutions/Sol_WilliamsSSE_direct.lean#L20025) · [`WilliamsSSE.Periods.Plan.value_inverse`](Solutions/Sol_WilliamsSSE_direct.lean#L20035) · [`WilliamsSSE.SG.twice`](Solutions/Sol_WilliamsSSE_direct.lean#L19795) · [`WilliamsSSE.SG.aligned_zero`](Solutions/Sol_WilliamsSSE_direct.lean#L20281) · [`WilliamsSSE.Paper.Sharp.sufficient`](Paper/SharpBinomial.lean#L35)  
[`WilliamsSSE.Paper.Sharp.factorial_sufficient`](Paper/SharpBinomial.lean#L55) · [`WilliamsSSE.Paper.Sharp.two`](Paper/SharpValues.lean#L20) · [`WilliamsSSE.Paper.Sharp.three`](Paper/SharpValues.lean#L21) · [`WilliamsSSE.Paper.Sharp.common`](Paper/SharpCommon.lean#L20) · [`WilliamsSSE.Paper.Sharp.separate_degree`](Paper/SharpDegree.lean#L56)  
[`WilliamsSSE.Paper.Sharp.sample_degree`](Paper/SharpInputs.lean#L35) · [`WilliamsSSE.Paper.Sharp.sgmod`](Paper/SharpRule.lean#L47) · [`WilliamsSSE.Paper.Sharp.nonnegative`](Paper/SharpRule.lean#L53) · [`WilliamsSSE.Paper.Sharp.choose_signed`](Paper/SharpSigned.lean#L30) · [`WilliamsSSE.Paper.Sharp.samples_needed`](Paper/SharpGrid.lean#L16)  
[`WilliamsSSE.Paper.Sharp.interpolate_grid`](Paper/SharpInterpolate.lean#L38) · [`WilliamsSSE.Paper.SignGyration.counted`](Paper/GyrationParity.lean#L20) · [`WilliamsSSE.Paper.SignGyration.twice`](Paper/GyrationParity.lean#L27) · [`WilliamsSSE.Paper.SignGyration.sign_parity`](Paper/GyrationParity.lean#L32) · [`WilliamsSSE.Paper.SignGyration.signAt_succ`](Paper/GyrationParity.lean#L41)  
[`WilliamsSSE.Paper.SignGyration.is_bit`](Paper/GyrationParity.lean#L46) · [`WilliamsSSE.Paper.SignGyration.term_eq`](Paper/GyrationSeries.lean#L24) · [`WilliamsSSE.Paper.SignGyration.read`](Paper/GyrationSeries.lean#L17) · [`WilliamsSSE.Paper.SignGyration.sum_until`](Paper/GyrationSeries.lean#L28) · [`WilliamsSSE.Paper.SignGyration.late`](Paper/GyrationSeries.lean#L41)  
[`WilliamsSSE.Paper.SignGyration.sign_entry`](Paper/GyrationSeries.lean#L47) · [`WilliamsSSE.Paper.SignGyration.odd_zero`](Paper/GyrationSelect.lean#L16) · [`WilliamsSSE.Paper.SignGyration.select`](Paper/GyrationSelect.lean#L21) · [`WilliamsSSE.Paper.SignGyration.total`](Paper/GyrationSelect.lean#L45) · [`WilliamsSSE.Paper.SignGyration.turns`](Paper/GyrationCoordinates.lean#L16)  
[`WilliamsSSE.Paper.SignGyration.contribution`](Paper/GyrationCoordinates.lean#L25) · [`WilliamsSSE.Paper.SignGyration.formula`](Paper/GyrationCoordinates.lean#L32) · [`WilliamsSSE.Paper.SignGyration.odd`](Paper/GyrationCoordinates.lean#L41) · [`WilliamsSSE.Paper.SignGyration.tables_read`](Paper/GyrationPaths.lean#L20) · [`WilliamsSSE.Paper.SignGyration.composition`](Paper/GyrationPaths.lean#L24)  
[`WilliamsSSE.Paper.SignGyration.negation`](Paper/GyrationPaths.lean#L29) · [`WilliamsSSE.Paper.SignGyration.actual`](Paper/GyrationPaths.lean#L34) · [`WilliamsSSE.Paper.SignGyration.image`](Paper/GyrationPaths.lean#L39) · [`WilliamsSSE.Paper.Machine.Term.locality`](Paper/ClippedSupport.lean#L26) · [`WilliamsSSE.Paper.Machine.Term.nextRow_eq`](Paper/ClippedRows.lean#L31)  
[`WilliamsSSE.Paper.Machine.Term.primitive`](Paper/ClippedPrimitive.lean#L12) · [`WilliamsSSE.Paper.Machine.Can.primitive`](Paper/ProgramPrimitive.lean#L20) · [`WilliamsSSE.Paper.EdgeCoordinate.primitive`](Paper/EdgePrimitive.lean#L16)  

**Definitions and data**  
[`WilliamsSSE.Periods.Plan.value`](Solutions/Sol_WilliamsSSE_direct.lean#L20019) · [`WilliamsSSE.SG.rotation`](Solutions/Sol_WilliamsSSE_direct.lean#L19757) · [`WilliamsSSE.SG.sign`](Solutions/Sol_WilliamsSSE_direct.lean#L19777) · [`WilliamsSSE.SG.plan`](Solutions/Sol_WilliamsSSE_direct.lean#L19803) · [`WilliamsSSE.SG.rule`](Solutions/Sol_WilliamsSSE_direct.lean#L19831)  
[`WilliamsSSE.Paper.Sharp.period`](Paper/SharpBinomial.lean#L17) · [`WilliamsSSE.Paper.Sharp.series`](Paper/SharpSeries.lean#L16) · [`WilliamsSSE.Paper.SignGyration.inversions`](Paper/GyrationParity.lean#L15) · [`WilliamsSSE.Paper.SignGyration.parity`](Paper/GyrationParity.lean#L18) · [`WilliamsSSE.Paper.SignGyration.signAt`](Paper/GyrationParity.lean#L38)  
[`WilliamsSSE.Paper.SignGyration.term`](Paper/GyrationSeries.lean#L15) · [`WilliamsSSE.Paper.SignGyration.bitSum`](Paper/GyrationSelect.lean#L13) · [`WilliamsSSE.Paper.SignGyration.coordinates`](Paper/GyrationPaths.lean#L17) · [`WilliamsSSE.Paper.EdgeCoordinate.value`](Paper/EdgePrimitive.lean#L12)  

<a id="claim-18-1"></a>

### Lemma 18.1 · Signed independence and decorated periodic data

[PDF p. 99](pdf/sse-decidability-identification.pdf#page=99) · [TeX line 7222](pdf/sse-decidability-identification.tex#L7222) · [Lean statements](Statements.lean#L1545) · **Direct**

Signed integer presentations use generators in one module to fix the action. The triangle proof precedes the kernel-size calculation. A decorated step allows arbitrary compatible edge packings with the time correction included.

**Theorems**  
[`Williams.StationaryTriangles.determined`](Solutions/Sol_WilliamsSSE_direct.lean#L2904) · [`Williams.StationaryTriangles.unique_sum`](Solutions/Sol_WilliamsSSE_direct.lean#L2910) · [`WilliamsSSE.Signed.integral`](Solutions/Sol_WilliamsSSE_direct.lean#L3095) · [`WilliamsSSE.Bridge.Charge.unique`](Solutions/Sol_WilliamsSSE_direct.lean#L61275) · [`WilliamsSSE.SG.triangle`](Solutions/Sol_WilliamsSSE_direct.lean#L19811)  
[`WilliamsSSE.SG.natural`](Solutions/Sol_WilliamsSSE_direct.lean#L19833) · [`WilliamsSSE.Paper.Sharp.nonnegative`](Paper/SharpRule.lean#L53) · [`WilliamsSSE.Paper.Sharp.sgmod`](Paper/SharpRule.lean#L47) · [`WilliamsSSE.Paper.Sharp.interpolate_grid`](Paper/SharpInterpolate.lean#L38) · [`WilliamsSSE.Paper.Decoration.Raw.price`](Paper/Decoration.lean#L90)  
[`WilliamsSSE.Paper.Decoration.Delayed.vector`](Paper/Delayed.lean#L51) · [`WilliamsSSE.Paper.Forward.signed_integral`](Paper/ForwardIndependence.lean#L23) · [`WilliamsSSE.Paper.Forward.signed`](Paper/ForwardVector.lean#L44) · [`WilliamsSSE.Paper.Forward.decorated`](Paper/ForwardIndependence.lean#L13) · [`WilliamsSSE.Paper.Transport.Path.sg`](Paper/TransportPath.lean#L49)  

**Definitions and data**  
[`Williams.StationaryTriangles.Same`](Solutions/Sol_WilliamsSSE_direct.lean#L2719) · [`WilliamsSSE.Bridge.Charge`](Solutions/Sol_WilliamsSSE_direct.lean#L61250)  

<a id="claim-18-2"></a>

### Proposition 18.2 · The size and the constant image by independent rotations

[PDF p. 101](pdf/sse-decidability-identification.pdf#page=101) · [TeX line 7362](pdf/sse-decidability-identification.tex#L7362) · [Lean statements](Statements.lean#L1564) · **Direct**

The kernel-order proof detects rotations on a padded identity and excludes nontrivial polynomial central images by the cycle comparison. The independent rotations on the binary full shift also have the stated cardinality and trivial intersection with actions over the identity. No prior kernel order is used in the size proof.

**Theorems**  
[`WilliamsSSE.Paper.Layers.zero_reading`](Paper/Layers.lean#L27) · [`WilliamsSSE.Paper.Layers.raise_relation`](Paper/Layers.lean#L41) · [`WilliamsSSE.Paper.Layers.no_relation`](Paper/Layers.lean#L63) · [`WilliamsSSE.Paper.Layers.top_order`](Paper/Layers.lean#L84) · [`WilliamsSSE.Paper.Layers.unique_digits`](Paper/Layers.lean#L110)  
[`WilliamsSSE.Paper.Layers.exact_size`](Paper/Layers.lean#L128) · [`WilliamsSSE.Detection.constant`](Solutions/Sol_WilliamsSSE_direct.lean#L71792) · [`WilliamsSSE.Paper.Layers.constants`](Paper/Rotations.lean#L67) · [`WilliamsSSE.Paper.Layers.full_image`](Paper/Rotations.lean#L81) · [`WilliamsSSE.Paper.Forward.spin_add`](Paper/ForwardSpinGroup.lean#L22)  
[`WilliamsSSE.Paper.Forward.spin_card`](Paper/ForwardRotations.lean#L37) · [`WilliamsSSE.Paper.Forward.spin_value`](Paper/ForwardRotations.lean#L26) · [`WilliamsSSE.Paper.Forward.forced_zero`](Paper/ForwardRotations.lean#L40) · [`WilliamsSSE.Paper.Forward.spin_character`](Paper/ForwardSpinGroup.lean#L44)  

**Definitions and data**  
[`WilliamsSSE.Paper.Forward.spins`](Paper/ForwardRotations.lean#L23)  

<a id="claim-18-3"></a>

### Theorem 18.3 · Sign-gyration in the forward column convention

[PDF p. 104](pdf/sse-decidability-identification.pdf#page=104) · [TeX line 7568](pdf/sse-decidability-identification.tex#L7568) · [Lean statements](Statements.lean#L1581) · **Direct**

The inverse of the first rectangle action is the forward column action g. Reversing both g and the point assignment negates the unquotiented value. The two realization equivalences require the ordered and tail hypotheses. The algorithm is a total computable function of the input code and the cutoff. It gives the signed list for any presentation and a list of zeros on invalid lag data. Representatives for the quotient are expressed in the paper’s basis.

**Theorems**  
[`WilliamsSSE.Paper.Transport.Recorded.intrinsic`](Paper/TransportTelescope.lean#L75) · [`WilliamsSSE.Paper.Transport.sg_comparison`](Paper/TransportDelta.lean#L80) · [`WilliamsSSE.Paper.Forward.back`](Paper/ForwardVector.lean#L13) · [`WilliamsSSE.Paper.Forward.basis`](Paper/ForwardDelta.lean#L17) · [`WilliamsSSE.Paper.Forward.inverse`](Paper/ForwardDelta.lean#L27)  
[`WilliamsSSE.Paper.Forward.comparison`](Paper/ForwardDelta.lean#L34) · [`WilliamsSSE.Paper.Forward.comparison_path`](Paper/ForwardPrescribed.lean#L20) · [`WilliamsSSE.Paper.Forward.aligned`](Paper/ForwardCompanion.lean#L40) · [`WilliamsSSE.Paper.Forward.modulo`](Paper/ForwardDelta.lean#L45) · [`WilliamsSSE.Paper.Forward.realization`](Paper/ForwardMixing.lean#L29)  
[`WilliamsSSE.Paper.Forward.primitive`](Paper/ForwardPrescribed.lean#L28) · [`WilliamsSSE.Paper.CharacterAlgorithm.packed_result`](Paper/CharacterCoverage.lean#L32) · [`WilliamsSSE.Paper.CharacterAlgorithm.algorithm`](Paper/CharacterOutput.lean#L36) · [`WilliamsSSE.Paper.CharacterAlgorithm.Returns.word`](Paper/CharacterOutput.lean#L44) · [`WilliamsSSE.Paper.CharacterAlgorithm.Returns.comparison`](Paper/CharacterClass.lean#L24)  
[`WilliamsSSE.Paper.CharacterAlgorithm.Returns.class_formula`](Paper/CharacterClass.lean#L17)  

**Definitions and data**  
[`WilliamsSSE.Paper.Forward.WordValue`](Paper/ForwardVector.lean#L41) · [`WilliamsSSE.Paper.Forward.symbols`](Paper/ForwardDelta.lean#L14) · [`WilliamsSSE.Paper.CharacterAlgorithm.unpack`](Paper/CharacterOutput.lean#L17) · [`WilliamsSSE.Paper.CharacterAlgorithm.Returns`](Paper/CharacterOutput.lean#L28)  

<a id="claim-18-4"></a>

### Lemma 18.4 · Every fitted companion height and common numbering

[PDF p. 105](pdf/sse-decidability-identification.pdf#page=105) · [TeX line 7659](pdf/sse-decidability-identification.tex#L7659) · [Lean statements](Statements.lean#L1603) · **Direct**

The equality at a single fitted height holds for every common numbering. The signed word charge is read with a minus sign in the symbol basis.

**Theorems**  
[`WilliamsSSE.Paper.Locality.exact_level`](Paper/LocalityCompare.lean#L17) · [`WilliamsSSE.Paper.Locality.extend_height`](Paper/LocalityHeight.lean#L31) · [`WilliamsSSE.Paper.Locality.fitted`](Paper/LocalityRead.lean#L18) · [`WilliamsSSE.Paper.Forward.endpoint`](Paper/ForwardCompanion.lean#L23) · [`WilliamsSSE.Paper.Forward.endpoint_word`](Paper/ForwardCompanion.lean#L31)  
[`WilliamsSSE.Paper.Forward.aligned`](Paper/ForwardCompanion.lean#L40)  

**Definitions and data**  
[`WilliamsSSE.Paper.Locality.Agree`](Paper/LocalityCompanion.lean#L13) · [`WilliamsSSE.Stack.toll`](Solutions/Sol_WilliamsSSE_direct.lean#L71525)  

<a id="claim-18-short"></a>

### Section 18.8 · Level two and the word of length eighteen

[TeX line 7998](pdf/sse-decidability-identification.tex#L7998) · [Lean statements](Statements.lean#L1613) · **Direct**

The table includes exact unreduced triples on the three odd rows. Its history gives the bases of the integral lattices in the rational images and the product of forward rectangles. The last step keeps the same basis.

**Theorems**  
[`WilliamsSSE.Paper.LowPeriods.kr_natural`](Paper/LowKR.lean#L49) · [`WilliamsSSE.Paper.LowPeriods.kim_roush`](Paper/LowSecond.lean#L25) · [`WilliamsSSE.Paper.LowPeriods.second_four`](Paper/LowSecond.lean#L32) · [`WilliamsSSE.Paper.RowTest.Echelon.mul`](Paper/RowPivots.lean#L26) · [`WilliamsSSE.Paper.RowTest.Echelon.integral`](Paper/RowRational.lean#L51)  
[`WilliamsSSE.Paper.RowTest.OntoQ.surjective`](Paper/RowRational.lean#L27) · [`WilliamsSSE.Paper.RowTest.Frame.basis`](Paper/RowImageBasis.lean#L41) · [`WilliamsSSE.Paper.RowTest.History.lastBasis`](Paper/RowHistory.lean#L43) · [`WilliamsSSE.Paper.RowTest.Trace.history`](Paper/RowHistory.lean#L40) · [`WilliamsSSE.Paper.RowTest.Trace.chain`](Paper/RowTrace.lean#L34)  
[`WilliamsSSE.Paper.RowTest.Ordinary27.record`](Paper/Ordinary27.lean#L1251) · [`WilliamsSSE.Paper.RowTest.nine_table`](Paper/RowNine.lean#L34)  

**Definitions and data**  
[`WilliamsSSE.Paper.LowPeriods.termA`](Paper/LowKR.lean#L16) · [`WilliamsSSE.Paper.LowPeriods.termB`](Paper/LowKR.lean#L19) · [`WilliamsSSE.Paper.LowPeriods.termC`](Paper/LowKR.lean#L22) · [`WilliamsSSE.Paper.LowPeriods.kr`](Paper/LowKR.lean#L29) · [`WilliamsSSE.Paper.RowTest.Echelon`](Paper/RowPivots.lean#L14)  
[`WilliamsSSE.Paper.RowTest.Image`](Paper/RowImageBasis.lean#L16) · [`WilliamsSSE.Paper.RowTest.History`](Paper/RowHistory.lean#L20)  

<a id="claim-18-cube"></a>

### Section 18.9 · Level three, operation count and three numerical words

[TeX line 8066](pdf/sse-decidability-identification.tex#L8066) · [Lean statements](Statements.lean#L1634) · **Direct**

The operation bound is for an integer representative. Constants and reuse are free. Addition, subtraction, multiplication and division by two or three each count once. The separate numerical history verifies every position of nonzero value and the forward product in each of the three words.

**Theorems**  
[`WilliamsSSE.Paper.LowPeriods.least_cycle`](Paper/LowTriplet.lean#L14) · [`WilliamsSSE.Paper.LowPeriods.free_sum`](Paper/LowTail.lean#L55) · [`WilliamsSSE.Paper.LowPeriods.five_cases`](Paper/LowTripleCounts.lean#L35) · [`WilliamsSSE.Paper.LowPeriods.triple_equation`](Paper/LowTripleCounts.lean#L49) · [`WilliamsSSE.Paper.LowPeriods.move_const_total`](Paper/LowTieCount.lean#L54)  
[`WilliamsSSE.Paper.LowPeriods.row_total`](Paper/LowThird.lean#L24) · [`WilliamsSSE.Paper.LowPeriods.three_natural`](Paper/LowThird.lean#L36) · [`WilliamsSSE.Paper.LowPeriods.signed_three`](Paper/LowNine.lean#L48) · [`WilliamsSSE.Paper.LowPeriods.third_nine`](Paper/LowNine.lean#L55) · [`WilliamsSSE.Paper.LowPeriods.Arithmetic.suffix_step`](Paper/ThirdSuffix.lean#L26)  
[`WilliamsSSE.Paper.LowPeriods.Arithmetic.all_tails`](Paper/ThirdSuffix.lean#L40) · [`WilliamsSSE.Paper.LowPeriods.Arithmetic.table_cost`](Paper/ThirdInputs.lean#L40) · [`WilliamsSSE.Paper.LowPeriods.Arithmetic.first_cost`](Paper/ThirdRead.lean#L31) · [`WilliamsSSE.Paper.LowPeriods.Arithmetic.rest_cost`](Paper/ThirdRest.lean#L24) · [`WilliamsSSE.Paper.LowPeriods.Arithmetic.charges_le`](Paper/ThirdCharges.lean#L16)  
[`WilliamsSSE.Paper.LowPeriods.Arithmetic.total`](Paper/ThirdFormulaCost.lean#L19) · [`WilliamsSSE.Paper.LowPeriods.Arithmetic.coordinate`](Paper/ThirdFormulaCost.lean#L29) · [`WilliamsSSE.Paper.RowTest.periodThree_eq`](Paper/RowCorrection.lean#L60) · [`WilliamsSSE.Paper.RowTest.OrdinaryZero.record`](Paper/OrdinaryZero.lean#L860) · [`WilliamsSSE.Paper.RowTest.OrdinaryOne.record`](Paper/OrdinaryOne.lean#L1610)  
[`WilliamsSSE.Paper.RowTest.OrdinaryTwo.record`](Paper/OrdinaryTwo.lean#L1610) · [`WilliamsSSE.Paper.RowTest.ten_table`](Paper/RowTen.lean#L73)  

**Definitions and data**  
[`WilliamsSSE.Paper.LowPeriods.threeSum`](Paper/LowThird.lean#L20) · [`WilliamsSSE.Paper.LowPeriods.Arithmetic.Op`](Paper/ThirdProgram.lean#L13) · [`WilliamsSSE.Paper.LowPeriods.Arithmetic.Run`](Paper/ThirdProgram.lean#L25) · [`WilliamsSSE.Paper.LowPeriods.Arithmetic.Term`](Paper/ThirdProgram.lean#L47) · [`WilliamsSSE.Paper.LowPeriods.Arithmetic.charges`](Paper/ThirdCharges.lean#L12)  

<a id="claim-18-5"></a>

### Corollary 18.5 · The Kim–Roush seven-state example

[PDF p. 113](pdf/sse-decidability-identification.pdf#page=113) · [TeX line 8223](pdf/sse-decidability-identification.tex#L8223) · [Lean statements](Statements.lean#L1663) · **Direct**

Here forward is S and backward is R. The six parity triples use the sums in Section 18.8. The final theorem includes the lag-seven witness, separation, exact count of strong classes and realization on both sides.

**Theorems**  
[`WilliamsSSE.Paper.Central.classification`](Paper/CentralClassification.lean#L28) · [`WilliamsSSE.Paper.Central.Model7.crossA`](Paper/CentralData7.lean#L82) · [`WilliamsSSE.Paper.Central.Model7.crossB`](Paper/CentralData7.lean#L83) · [`WilliamsSSE.Paper.Central.Model7.delay_eq`](Paper/CentralData7.lean#L221) · [`WilliamsSSE.Paper.Central.Model7.cycles`](Paper/PlaceCycles.lean#L24)  
[`WilliamsSSE.Paper.Central.Model7.short`](Paper/PlaceShort.lean#L33) · [`WilliamsSSE.Paper.Central.Model7.tail`](Paper/CentralSeven.lean#L48) · [`WilliamsSSE.Paper.Central.Model7.both_char`](Paper/CentralChar.lean#L35) · [`WilliamsSSE.Paper.Central.Model7.polynomial_eq`](Paper/CentralChar.lean#L30) · [`WilliamsSSE.Paper.Central.Model7.det_A`](Paper/CentralChar.lean#L41)  
[`WilliamsSSE.Paper.Central.Model7.fixed`](Paper/CentralField7.lean#L99) · [`WilliamsSSE.Paper.Central.Model7.irreducible`](Paper/CentralField7.lean#L104) · [`WilliamsSSE.Paper.Central.Model7.real`](Paper/CentralThreeRoots.lean#L17) · [`WilliamsSSE.Paper.Central.Model7.forward_1`](Paper/CentralSeptic.lean#L27) · [`WilliamsSSE.Paper.Central.Model7.forward_2`](Paper/CentralSeptic.lean#L32)  
[`WilliamsSSE.Paper.Central.Model7.forward_3`](Paper/CentralSeptic.lean#L37) · [`WilliamsSSE.Paper.Central.Model7.reverse_mod_1`](Paper/CentralSeptic.lean#L42) · [`WilliamsSSE.Paper.Central.Model7.reverse_mod_2`](Paper/CentralSeptic.lean#L47) · [`WilliamsSSE.Paper.Central.Model7.reverse_mod_3`](Paper/CentralSeptic.lean#L52) · [`WilliamsSSE.Paper.Central.Model7.all_determinants`](Paper/CentralUnitDet.lean#L94)  
[`WilliamsSSE.Paper.Central.Model7.simple_roots`](Paper/CentralSimple.lean#L47) · [`WilliamsSSE.Paper.Central.Model7.minor_eq`](Paper/CentralSquareSeven.lean#L28) · [`WilliamsSSE.Paper.Central.Model7.table_det`](Paper/CentralSquareSeven.lean#L21) · [`WilliamsSSE.Paper.Central.Model7.residue_basis`](Paper/PlaceTwoBases.lean#L29) · [`WilliamsSSE.Paper.Central.Model7.ordered_rank`](Paper/PlaceTwoBases.lean#L40)  
[`WilliamsSSE.Paper.RowTest.seven_bits`](Paper/RowSevenBits.lean#L15) · [`WilliamsSSE.Paper.Central.Model7.vanishing`](Paper/CentralVanish7.lean#L93) · [`WilliamsSSE.Paper.Central.Model7.result`](Paper/CentralSeven.lean#L61)  

**Definitions and data**  
[`WilliamsSSE.Paper.Central.Classified`](Paper/CentralClassification.lean#L18) · [`WilliamsSSE.Paper.Central.AllRealized`](Paper/CentralFlat.lean#L43) · [`WilliamsSSE.Paper.Central.Model7.A`](Paper/CentralData7.lean#L16) · [`WilliamsSSE.Paper.Central.Model7.B`](Paper/CentralData7.lean#L25) · [`WilliamsSSE.Paper.Central.Model7.forward`](Paper/CentralData7.lean#L34)  
[`WilliamsSSE.Paper.Central.Model7.backward`](Paper/CentralData7.lean#L43) · [`WilliamsSSE.Paper.Central.Model7.array`](Paper/CentralSquareSeven.lean#L14)  

<a id="claim-18-6"></a>

### Proposition 18.6 · Order and the binary pair of size five

[PDF p. 114](pdf/sse-decidability-identification.pdf#page=114) · [TeX line 8329](pdf/sse-decidability-identification.tex#L8329) · [Lean statements](Statements.lean#L1700) · **Direct**

Here forward is R and backward is S. The integer triples use the sums in Section 18.8. The independent pivot formula agrees after reduction. The negative identity cancels the relative value, and no ordered unit cancels it.

**Theorems**  
[`WilliamsSSE.Paper.Central.Model5.binary`](Paper/CentralFive.lean#L36) · [`WilliamsSSE.Paper.Central.Model5.cycles`](Paper/PlaceCycles.lean#L17) · [`WilliamsSSE.Paper.Central.Model5.short`](Paper/PlaceShort.lean#L25) · [`WilliamsSSE.Paper.Central.Model5.tail`](Paper/CentralFive.lean#L18) · [`WilliamsSSE.Paper.Central.Model5.crossA`](Paper/CentralData5.lean#L68)  
[`WilliamsSSE.Paper.Central.Model5.crossB`](Paper/CentralData5.lean#L69) · [`WilliamsSSE.Paper.Central.Model5.delay_eq`](Paper/CentralData5.lean#L198) · [`WilliamsSSE.Paper.Central.Model5.both_char`](Paper/CentralChar.lean#L20) · [`WilliamsSSE.Paper.Central.Model5.polynomial_eq`](Paper/CentralChar.lean#L15) · [`WilliamsSSE.Paper.Central.Model5.det_A`](Paper/CentralChar.lean#L26)  
[`WilliamsSSE.Paper.Central.Model5.fixed`](Paper/CentralField5.lean#L74) · [`WilliamsSSE.Paper.Central.Model5.irreducible`](Paper/CentralField5.lean#L79) · [`WilliamsSSE.Paper.Central.Model5.real`](Paper/CentralModels.lean#L39) · [`WilliamsSSE.Paper.Central.Model5.qh`](Paper/CentralQH.lean#L16) · [`WilliamsSSE.Paper.Central.Model5.q_value`](Paper/CentralQH.lean#L23)  
[`WilliamsSSE.Paper.Central.Model5.h_value`](Paper/CentralQH.lean#L28) · [`WilliamsSSE.Paper.Central.Model5.h_nonneg`](Paper/CentralQH.lean#L33) · [`WilliamsSSE.Paper.Central.Model5.simple_roots`](Paper/CentralSimple.lean#L36) · [`WilliamsSSE.Paper.Central.Model5.entry0_0`](Paper/CentralTable5.lean#L18) · [`WilliamsSSE.Paper.Central.Model5.entry0_1`](Paper/CentralTable5.lean#L25)  
[`WilliamsSSE.Paper.Central.Model5.entry1_0`](Paper/CentralTable5.lean#L36) · [`WilliamsSSE.Paper.Central.Model5.entry1_1`](Paper/CentralTable5.lean#L43) · [`WilliamsSSE.Paper.Central.Model5.minor_eq`](Paper/CentralSquare.lean#L29) · [`WilliamsSSE.Paper.Central.Model5.residue_basis`](Paper/PlaceTwoBases.lean#L15) · [`WilliamsSSE.Paper.Central.Model5.ordered_rank`](Paper/PlaceTwoBases.lean#L22)  
[`WilliamsSSE.Paper.RowTest.five_terms`](Paper/RowFiveBits.lean#L15) · [`WilliamsSSE.Paper.Central.Model5.sign_needed`](Paper/PlaceCancellation.lean#L16) · [`WilliamsSSE.Paper.Central.Model5.vanishing`](Paper/CentralVanish5.lean#L42) · [`WilliamsSSE.Paper.Central.Model5.result`](Paper/CentralFive.lean#L40)  

**Definitions and data**  
[`WilliamsSSE.Paper.Central.Model5.A`](Paper/CentralData5.lean#L16) · [`WilliamsSSE.Paper.Central.Model5.B`](Paper/CentralData5.lean#L23) · [`WilliamsSSE.Paper.Central.Model5.forward`](Paper/CentralData5.lean#L30) · [`WilliamsSSE.Paper.Central.Model5.backward`](Paper/CentralData5.lean#L37) · [`WilliamsSSE.Paper.Central.Model5.returnPath`](Paper/CentralData5.lean#L189)  

<a id="claim-18-7"></a>

### Remark 18.7 · The general residue test

[PDF p. 115](pdf/sse-decidability-identification.pdf#page=115) · [TeX line 8433](pdf/sse-decidability-identification.tex#L8433) · [Lean statements](Statements.lean#L1736) · **Direct**

For primitive unimodular matrices with irreducible rational characteristic polynomial the sign contributes exactly one dimension at two. A minor meeting the bound gives a basis consisting of the selected unit classes. Their positive representatives generate the image in any finite abelian group of prime-power order for the given prime.

**Theorems**  
[`WilliamsSSE.Paper.Central.Criteria.injective`](Paper/PlaceUnit.lean#L48) · [`WilliamsSSE.Paper.Central.Criteria.degree`](Paper/PlaceField.lean#L48) · [`WilliamsSSE.Paper.Central.Criteria.unit_bound`](Paper/PlaceLattice.lean#L72) · [`WilliamsSSE.Paper.Central.Criteria.torsion_free`](Paper/PlaceFiniteOrder.lean#L46) · [`WilliamsSSE.Paper.Central.Criteria.torsion`](Paper/PlaceSign.lean#L13)  
[`WilliamsSSE.Paper.Central.Criteria.ordered_free`](Paper/PlaceFreeRank.lean#L13) · [`WilliamsSSE.Paper.Central.Criteria.retract`](Paper/PlaceProjection.lean#L48) · [`WilliamsSSE.Paper.Central.Criteria.dichotomy`](Paper/PlaceProjection.lean#L52) · [`WilliamsSSE.Paper.Central.Criteria.project_eq`](Paper/PlaceQuotient.lean#L25) · [`WilliamsSSE.Paper.Central.Criteria.sign_survives`](Paper/PlaceSign.lean#L32)  
[`WilliamsSSE.Paper.Central.Criteria.rank_signed`](Paper/PlaceFreeRank.lean#L31) · [`WilliamsSSE.Paper.Central.Criteria.rank_bound`](Paper/PlaceBound.lean#L15) · [`WilliamsSSE.Paper.Central.Criteria.eigenline`](Paper/PlaceLine.lean#L30) · [`WilliamsSSE.Paper.Central.Criteria.line_action`](Paper/PlaceCharacter.lean#L33) · [`WilliamsSSE.Paper.Central.Criteria.size`](Paper/PlaceRoots.lean#L18)  
[`WilliamsSSE.Paper.Central.Criteria.rootTest_eq`](Paper/PlaceCharacter.lean#L50) · [`WilliamsSSE.Paper.Central.Criteria.sample_basis`](Paper/PlaceRealBasis.lean#L29) · [`WilliamsSSE.Paper.Central.Criteria.Complete.generates`](Paper/PlaceGeneration.lean#L26) · [`WilliamsSSE.Paper.Central.Criteria.signed_and_ordered`](Paper/PlaceTest.lean#L27)  

**Definitions and data**  
[`WilliamsSSE.Paper.Central.Criteria.embedding`](Paper/PlaceUnit.lean#L42) · [`WilliamsSSE.Paper.Central.Criteria.adjust`](Paper/PlaceProjection.lean#L42) · [`WilliamsSSE.Paper.Central.Criteria.Powers`](Paper/PlaceQuotient.lean#L15) · [`WilliamsSSE.Paper.Central.Criteria.Simple`](Paper/PlaceLine.lean#L18) · [`WilliamsSSE.Paper.Central.Criteria.minor`](Paper/PlaceMinor.lean#L28)  

<a id="section-19"></a>

## 19. Evaluation by successive pivots

<a id="claim-19-1"></a>

### Proposition 19.1 · Pivot comparison for the inverse arrow

[PDF p. 119](pdf/sse-decidability-identification.pdf#page=119) · [TeX line 8665](pdf/sse-decidability-identification.tex#L8665) · [Lean statements](Statements.lean#L1762) · **Direct**

The endpoint uses multiplicities at the extra precision. The symbol sum gives the class of the inverse column arrow. The exact form also identifies a marked correspondence and adjusts the value for any other identification.

**Theorems**  
[`WilliamsSSE.Paper.TriangleSymbol.exact_crossing`](Paper/TriangleCrossing.lean#L16) · [`WilliamsSSE.Paper.SchurLift.price_formula`](Paper/SchurConcrete.lean#L66) · [`WilliamsSSE.Paper.Sorting.endpoint`](Paper/TorusRead.lean#L48) · [`WilliamsSSE.Paper.Transport.evaluation`](Paper/TransportEvaluation.lean#L71) · [`WilliamsSSE.Paper.Transport.exact_pivot`](Paper/TransportDelta.lean#L86)  
[`WilliamsSSE.Paper.Forward.one_step`](Paper/ForwardCosts.lean#L20) · [`WilliamsSSE.Paper.Forward.vertexPair_eq`](Paper/ForwardCosts.lean#L27) · [`WilliamsSSE.Paper.Forward.vertex`](Paper/ForwardCosts.lean#L31) · [`WilliamsSSE.Paper.Forward.pivot`](Paper/ForwardPivot.lean#L26) · [`WilliamsSSE.Paper.Forward.pivot_symbol`](Paper/ForwardPivot.lean#L20)  
[`WilliamsSSE.Paper.Forward.prescribed_inverse`](Paper/ForwardPivot.lean#L34) · [`WilliamsSSE.Paper.Forward.pivot_exact`](Paper/ForwardPivot.lean#L42)  

**Definitions and data**  
[`WilliamsSSE.Paper.Transport.pairSum`](Paper/TransportBlocks.lean#L62) · [`WilliamsSSE.Paper.Transport.crossingSum`](Paper/TransportPairs.lean#L42) · [`WilliamsSSE.Paper.Transport.endpoint`](Paper/TransportEvaluation.lean#L63)  

<a id="claim-19-2"></a>

### Proposition 19.2 · Sharp moduli for symbols and pivots

[PDF p. 120](pdf/sse-decidability-identification.pdf#page=120) · [TeX line 8767](pdf/sse-decidability-identification.tex#L8767) · [Lean statements](Statements.lean#L1779) · **Direct**

The symbol test quantifies over integer polynomials, checking exactly the coefficients below the truncation degree. The pivot test allows all rectangle sizes. Minimality concerns the unquotiented coordinate for all inputs.

**Theorems**  
[`WilliamsSSE.Paper.Residues.divisible`](Paper/ResiduePower.lean#L32) · [`WilliamsSSE.Paper.Residues.upper`](Paper/ResidueUpper.lean#L32) · [`WilliamsSSE.Paper.Residues.Uniform.terminal`](Paper/ResidueTest.lean#L16) · [`WilliamsSSE.Paper.Residues.Terminal.forces`](Paper/ResidueNeeded.lean#L28) · [`WilliamsSSE.Paper.Residues.exact_modulus`](Paper/ResidueExact.lean#L37)  
[`WilliamsSSE.Paper.Residues.common_iff`](Paper/ResidueCommon.lean#L54) · [`WilliamsSSE.Paper.Scan.stable`](Paper/ScanCongruence.lean#L42) · [`WilliamsSSE.Paper.Scan.horner`](Paper/ScanHorner.lean#L41) · [`WilliamsSSE.Paper.Scan.StableAt.terminal`](Paper/ScanExact.lean#L17) · [`WilliamsSSE.Paper.Scan.exact_modulus`](Paper/ScanExact.lean#L35)  
[`WilliamsSSE.Paper.Scan.common_iff`](Paper/ScanExact.lean#L39) · [`WilliamsSSE.Paper.Coefficients.divides_iff`](Paper/CoefficientDigits.lean#L38) · [`WilliamsSSE.Paper.Coefficients.polynomial_iff`](Paper/CoefficientSymbolTest.lean#L20) · [`WilliamsSSE.Paper.Coefficients.exact_precision`](Paper/CoefficientSymbolTest.lean#L35) · [`WilliamsSSE.Paper.Coefficients.common_precision`](Paper/CoefficientSymbolTest.lean#L40)  

**Definitions and data**  
[`WilliamsSSE.Paper.Residues.radical`](Paper/ResidueUpper.lean#L13) · [`WilliamsSSE.Paper.Residues.bound`](Paper/ResidueUpper.lean#L15) · [`WilliamsSSE.Paper.Residues.common`](Paper/ResidueCommon.lean#L16) · [`WilliamsSSE.Paper.Residues.Permitted`](Paper/ResidueSymbol.lean#L13) · [`WilliamsSSE.Paper.Residues.digit`](Paper/ResidueSymbol.lean#L49)  
[`WilliamsSSE.Paper.Scan.Equivalent`](Paper/ScanPolynomial.lean#L44) · [`WilliamsSSE.Paper.Scan.StableAt`](Paper/ScanCongruence.lean#L38) · [`WilliamsSSE.Paper.Coefficients.coefficients`](Paper/CoefficientDigits.lean#L13) · [`WilliamsSSE.Paper.Coefficients.OnPolynomials`](Paper/CoefficientSymbolTest.lean#L14)  

<a id="claim-19-3"></a>

### Corollary 19.3 · Actual reduction on the relative groups

[PDF p. 122](pdf/sse-decidability-identification.pdf#page=122) · [TeX line 8870](pdf/sse-decidability-identification.tex#L8870) · [Lean statements](Statements.lean#L1805) · **Direct**

In this namespace N is the level and q is the coefficient modulus. The map on relative kernels is induced by reducing polynomial coefficients and sends each stated generator to the same symbol. Its image in that slot has order gcd(d, q divided by the radical of q). The least modulus among q at least two is taken for levels at least two.

**Theorems**  
[`WilliamsSSE.Paper.Coefficients.kernel`](Paper/CoefficientKernel.lean#L36) · [`WilliamsSSE.Paper.Coefficients.criterion`](Paper/CoefficientKernel.lean#L48) · [`WilliamsSSE.Paper.Coefficients.onto_pi`](Paper/CoefficientDiagram.lean#L25) · [`WilliamsSSE.Paper.Coefficients.onto_reduceH`](Paper/CoefficientTarget.lean#L53) · [`WilliamsSSE.Paper.Coefficients.quotient`](Paper/CoefficientActual.lean#L61)  
[`WilliamsSSE.Paper.Coefficients.coefficient_map`](Paper/CoefficientDigits.lean#L18) · [`WilliamsSSE.Paper.Coefficients.standard_symbols`](Paper/CoefficientArrow.lean#L17) · [`WilliamsSSE.Paper.Coefficients.arrow_word`](Paper/CoefficientArrow.lean#L29) · [`WilliamsSSE.Paper.Coefficients.arrow_formula`](Paper/CoefficientArrow.lean#L35) · [`WilliamsSSE.Paper.Coefficients.hbar_symbol`](Paper/CoefficientBasis.lean#L35)  
[`WilliamsSSE.Paper.Coefficients.reduced_here`](Paper/CoefficientOrder.lean#L13) · [`WilliamsSSE.Paper.Coefficients.reduced_off`](Paper/CoefficientOrder.lean#L21) · [`WilliamsSSE.Paper.Coefficients.hbar_order`](Paper/CoefficientOrder.lean#L47) · [`WilliamsSSE.Paper.Coefficients.arrow_iff`](Paper/CoefficientArrow.lean#L39) · [`WilliamsSSE.Paper.Coefficients.minimum`](Paper/CoefficientLeast.lean#L23)  
[`WilliamsSSE.Paper.Coefficients.all_one`](Paper/CoefficientLeast.lean#L38)  

**Definitions and data**  
[`WilliamsSSE.Paper.Coefficients.dropPrimes`](Paper/CoefficientRadical.lean#L19) · [`WilliamsSSE.Paper.Coefficients.Product`](Paper/CoefficientDiagram.lean#L19) · [`WilliamsSSE.Paper.Coefficients.pi`](Paper/CoefficientDiagram.lean#L21) · [`WilliamsSSE.Paper.Coefficients.Series`](Paper/CoefficientSeries.lean#L20) · [`WilliamsSSE.Paper.Coefficients.seriesEquiv`](Paper/CoefficientSeries.lean#L68)  
[`WilliamsSSE.Paper.Coefficients.relativeSeries`](Paper/CoefficientActual.lean#L20) · [`WilliamsSSE.Paper.Coefficients.transport`](Paper/CoefficientActual.lean#L39) · [`WilliamsSSE.Paper.Coefficients.coordinateIso`](Paper/CoefficientActual.lean#L51)  

<a id="section-20"></a>

## 20. The cost of testing a given action

<a id="claim-20-1"></a>

### Theorem 20.1 · Polynomial bit time for a prescribed rectangle

[PDF p. 124](pdf/sse-decidability-identification.pdf#page=124) · [TeX line 9021](pdf/sse-decidability-identification.tex#L9021) · [Lean statements](Statements.lean#L1831) · **Direct**

The test takes arbitrary signed entries and makes no initial commutation assumption. Its yes predicate quantifies over a natural delay and a nonnegative word with the stated product. The cost bounds use both total entry length and the actual length of the packed code. These tests also have a local work-tape implementation. The bound counts every input bit and one final move to set the Boolean answer.

**Theorems**  
[`WilliamsSSE.Paper.Prescription.requested_iff`](Paper/PrescribeReduce.lean#L22) · [`WilliamsSSE.Paper.Prescription.verify_iff`](Paper/PrescribeReduce.lean#L40) · [`WilliamsSSE.Paper.Prescription.correct_relabel`](Paper/PrescribeLabels.lean#L44) · [`WilliamsSSE.Paper.Fast.Stair.good`](Paper/TimePrimitiveTest.lean#L70) · [`WilliamsSSE.Paper.Fast.Entries.requested`](Paper/TimePrescription.lean#L34)  
[`WilliamsSSE.Paper.Fast.triple_injective`](Paper/TimeTriple.lean#L25) · [`WilliamsSSE.Paper.Fast.triple_bits`](Paper/TimeTriple.lean#L36) · [`WilliamsSSE.Paper.Fast.Length.triple_low`](Paper/TimeSignedLength.lean#L38) · [`WilliamsSSE.Paper.Fast.requested_time`](Paper/TimePrescription.lean#L42) · [`WilliamsSSE.Paper.Fast.Length.requested_bits`](Paper/TimeByLength.lean#L13)  
[`WilliamsSSE.Paper.Fast.Polytime.local_time`](Paper/LocalBinaryTime.lean#L22) · [`WilliamsSSE.Paper.Fast.Polytime.on_bits`](Paper/LocalBinaryTime.lean#L39) · [`WilliamsSSE.Paper.Fast.BitTime.test`](Paper/LocalBinaryTest.lean#L26) · [`WilliamsSSE.Paper.Fast.requested_local`](Paper/LocalBinaryAlgorithms.lean#L9) · [`WilliamsSSE.Paper.Fast.stationary_local`](Paper/LocalBinaryAlgorithms.lean#L15)  

**Definitions and data**  
[`Williams.PositiveDelay.Requested`](Solutions/Sol_WilliamsSSE_direct.lean#L12141) · [`WilliamsSSE.Paper.Fast.tripleCode`](Paper/TimeTriple.lean#L21) · [`WilliamsSSE.Paper.Fast.tripleSize`](Paper/TimeTriple.lean#L22) · [`WilliamsSSE.Paper.Fast.requested`](Paper/TimePrescription.lean#L40) · [`WilliamsSSE.Paper.Machine.Bit.Device`](Paper/TapeDevice.lean#L32)  
[`WilliamsSSE.Paper.Machine.Bit.Track`](Paper/TapeDevice.lean#L45) · [`WilliamsSSE.Paper.Fast.Spent`](Paper/TimePath.lean#L16) · [`WilliamsSSE.Paper.Fast.Polytime`](Paper/TimeResult.lean#L15) · [`WilliamsSSE.Paper.Fast.LocalTime`](Paper/LocalBinaryTime.lean#L15) · [`WilliamsSSE.Paper.Fast.BitTime`](Paper/LocalBinaryTime.lean#L37)  
[`WilliamsSSE.Paper.Fast.BitTest`](Paper/LocalBinaryTest.lean#L13)  

<a id="claim-20-2"></a>

### Lemma 20.2 · Polynomial bit time for pivot evaluation and the zero test

[PDF p. 124](pdf/sse-decidability-identification.pdf#page=124) · [TeX line 9040](pdf/sse-decidability-identification.tex#L9040) · [Lean statements](Statements.lean#L1859) · **Direct**

The input records every letter and its direction, with unary level, dimensions and length. On valid words the relation subgroup is recovered from the counts. The returned vector represents the sum of signed costs modulo those relations. Level zero is included. The local machine writes the full report on the first tape. Its separate decision variant reads valid signed words and decides whether the class vanishes.

**Theorems**  
[`WilliamsSSE.Paper.Fast.Route.price_mod`](Paper/TimeRouteClass.lean#L33) · [`WilliamsSSE.Paper.Fast.Route.price_zero`](Paper/TimeRouteClass.lean#L45) · [`WilliamsSSE.Paper.Fast.Route.Packet.injective`](Paper/TimePacket.lean#L50) · [`WilliamsSSE.Paper.Fast.Route.Packet.bits`](Paper/TimePacket.lean#L27) · [`WilliamsSSE.Paper.Fast.Length.packet_low`](Paper/TimeLetterLength.lean#L46)  
[`WilliamsSSE.Paper.Fast.Route.Report.injective`](Paper/TimeReport.lean#L26) · [`WilliamsSSE.Paper.Fast.Route.Packet.relations`](Paper/TimeReport.lean#L42) · [`WilliamsSSE.Paper.Fast.Route.Packet.class_correct`](Paper/TimeReport.lean#L45) · [`WilliamsSSE.Paper.Fast.Route.Packet.correct`](Paper/TimeReadable.lean#L59) · [`WilliamsSSE.Paper.Fast.Entries.pivotSeries`](Paper/TimeEndpointData.lean#L36)  
[`WilliamsSSE.Paper.Fast.Entries.endpoint`](Paper/TimeEndpoint.lean#L41) · [`WilliamsSSE.Paper.Fast.Route.Packet.report_read`](Paper/TimeReport.lean#L51) · [`WilliamsSSE.Paper.Fast.Route.report_time`](Paper/TimeReport.lean#L61) · [`WilliamsSSE.Paper.Fast.Route.zero_time`](Paper/TimeReport.lean#L64) · [`WilliamsSSE.Paper.Fast.Length.report_bits`](Paper/TimeByLength.lean#L27)  
[`WilliamsSSE.Paper.Fast.Length.zero_bits`](Paper/TimeByLength.lean#L31) · [`WilliamsSSE.Paper.Fast.report_local`](Paper/LocalBinaryAlgorithms.lean#L20) · [`WilliamsSSE.Paper.Fast.zero_local`](Paper/LocalBinaryAlgorithms.lean#L23)  

**Definitions and data**  
[`WilliamsSSE.Paper.Fast.Route.Letter`](Paper/TimeRoute.lean#L17) · [`WilliamsSSE.Paper.Fast.Route.Runs`](Paper/TimeRoute.lean#L35) · [`WilliamsSSE.Paper.Fast.Route.fees`](Paper/TimeRoute.lean#L32) · [`WilliamsSSE.Paper.Fast.Route.Packet.code`](Paper/TimeReadable.lean#L47) · [`WilliamsSSE.Paper.Fast.Route.Packet.size`](Paper/TimeReadable.lean#L51)  
[`WilliamsSSE.Paper.Fast.Route.Report.code`](Paper/TimeReport.lean#L23)  

<a id="claim-20-action"></a>

### Section 20.2 · Fixed signed stationary invertibility

[TeX line 9139](pdf/sse-decidability-identification.tex#L9139) · [Lean statements](Statements.lean#L1885) · **Direct**

This test keeps the prescribed rectangle fixed. The type includes intertwining, a column equivalence running from B to A and the formula at level zero. The signed inverse test includes the zero-rank case.

**Theorems**  
[`WilliamsSSE.Paper.Stationary.Prescribed.lag`](Paper/StationaryFixed.lean#L13) · [`WilliamsSSE.Paper.Stationary.from_lag`](Paper/StationaryPrescribed.lean#L32) · [`WilliamsSSE.Paper.Stationary.fixed_lag_iff`](Paper/StationaryFixed.lean#L33) · [`WilliamsSSE.Paper.IntegerAlgorithm.stationary_iff`](Paper/AlgorithmStationary.lean#L28) · [`WilliamsSSE.Paper.Fast.Entries.inverseFor`](Paper/TimeStationary.lean#L17)  
[`WilliamsSSE.Paper.Fast.Entries.stationary`](Paper/TimeStationary.lean#L24) · [`WilliamsSSE.Paper.Fast.stationary_time`](Paper/TimeLagInput.lean#L40) · [`WilliamsSSE.Paper.Fast.Length.stationary_bits`](Paper/TimeByLength.lean#L21)  

**Definitions and data**  
[`WilliamsSSE.Paper.Stationary.Prescribed`](Paper/StationaryPrescribed.lean#L29) · [`WilliamsSSE.Paper.IntegerAlgorithm.inverseFor`](Paper/AlgorithmStationary.lean#L18) · [`WilliamsSSE.Paper.IntegerAlgorithm.stationary`](Paper/AlgorithmStationary.lean#L25)  

<a id="claim-20-exact"></a>

### Section 20.2, exact product · Signed word of twice the lag with literal forward product

[TeX line 9162](pdf/sse-decidability-identification.tex#L9162) · [Lean statements](Statements.lean#L1898) · **Direct**

The rank times height bound implies the row count times height bound. There is a single polynomial for the factor widths and another for the length of the actual binary word. The latter includes the signed rectangular entries and the intermediate dimensions. Neither witness bound assumes the prescribed reverse matrix is the reverse product.

**Theorems**  
[`WilliamsSSE.Paper.ImageBasis.Layer.factor`](Paper/ImageRestriction.lean#L32) · [`WilliamsSSE.Paper.ImageBasis.in_box`](Paper/ImageHeight.lean#L12) · [`WilliamsSSE.Paper.ImageBasis.rank_height`](Paper/ImageHeight.lean#L35) · [`WilliamsSSE.Paper.ImageBasis.bounded_basis`](Paper/ImageHeight.lean#L50) · [`WilliamsSSE.Paper.ImageBasis.scaled`](Paper/ImageCoordinates.lean#L20)  
[`WilliamsSSE.Paper.ImageBasis.coordinate`](Paper/ImageCoordinates.lean#L26) · [`WilliamsSSE.Paper.ImageBasis.choose_layer`](Paper/ImageLayer.lean#L39) · [`WilliamsSSE.Paper.ImageBasis.ladder`](Paper/ImageLadder.lean#L31) · [`WilliamsSSE.Paper.ImageBasis.dual_layer`](Paper/ImageEnd.lean#L20) · [`WilliamsSSE.Paper.ImageBasis.literal`](Paper/ImageLiteral.lean#L17)  
[`WilliamsSSE.Paper.ImageBasis.bounded_literal`](Paper/ImageLiteralSize.lean#L13) · [`WilliamsSSE.Paper.ImageBasis.Written.runs`](Paper/ImageLetters.lean#L29) · [`WilliamsSSE.Paper.ImageBasis.Written.charged`](Paper/ImageLetters.lean#L35) · [`WilliamsSSE.Paper.ImageBasis.string_injective`](Paper/ImageEncoded.lean#L22) · [`WilliamsSSE.Paper.ImageBasis.list_size`](Paper/ImageWordCost.lean#L19)  

**Definitions and data**  
[`WilliamsSSE.Paper.ImageBasis.Layer`](Paper/ImageLayer.lean#L23) · [`WilliamsSSE.Paper.ImageBasis.Path`](Paper/ImagePath.lean#L13) · [`WilliamsSSE.Paper.ImageBasis.Written`](Paper/ImageLetters.lean#L21)  

<a id="claim-20-basis"></a>

### Section 20.2, intermediate bases · The image basis algorithm and the two chains of bases

[TeX line 9212](pdf/sse-decidability-identification.tex#L9212) · [Lean statements](Statements.lean#L1918) · **Direct**

The bordered minor gives the row projection and the lifting formula. Two division steps suffice to halve the second entry. The constructed basis spans exactly the given column lattice and has independent columns. The signed comparison evaluates the costs in polynomial bit time.

**Theorems**  
[`WilliamsSSE.Paper.Fast.ColumnBasis.lift_project`](Paper/TimeDetReserve.lean#L42) · [`WilliamsSSE.Paper.Fast.ColumnBasis.divisor_ne`](Paper/TimeDetReserve.lean#L48) · [`WilliamsSSE.Paper.Fast.ColumnBasis.initial_span`](Paper/TimeDilation.lean#L45) · [`WilliamsSSE.Paper.Fast.ColumnBasis.exchange_span`](Paper/TimeEuclidPair.lean#L50) · [`WilliamsSSE.Paper.Fast.ColumnBasis.halves`](Paper/TimeRemainder.lean#L57)  
[`WilliamsSSE.Paper.Fast.ColumnBasis.clear_zero`](Paper/TimeHalving.lean#L50) · [`WilliamsSSE.Paper.Fast.ColumnBasis.triangular_correct`](Paper/TimeRows.lean#L53) · [`WilliamsSSE.Paper.Fast.ColumnBasis.basis_correct`](Paper/TimeIntegralBase.lean#L60) · [`WilliamsSSE.Paper.Fast.Entries.basis`](Paper/TimeColumnBasis.lean#L32) · [`WilliamsSSE.Paper.Fast.Stair.middle_ok`](Paper/TimeFrame.lean#L55)  
[`WilliamsSSE.Paper.Fast.Stair.between_ok`](Paper/TimeFrame.lean#L64) · [`WilliamsSSE.Paper.Fast.Stair.solve_ok`](Paper/TimeFactor.lean#L21) · [`WilliamsSSE.Paper.Fast.Stair.rise_ok`](Paper/TimeFactor.lean#L35) · [`WilliamsSSE.Paper.Fast.Stair.fall_ok`](Paper/TimeFactor.lean#L38) · [`WilliamsSSE.Paper.Fast.Stair.literal`](Paper/TimeCharge.lean#L31)  
[`WilliamsSSE.Paper.Fast.Stair.total_time`](Paper/TimeClimbCost.lean#L39)  

<a id="claim-20-perron"></a>

### Section 20.3 · The primitive comparison and the Perron sign test

[TeX line 9273](pdf/sse-decidability-identification.tex#L9273) · [Lean statements](Statements.lean#L1936) · **Direct**

For arbitrary integral columns the separate sign machine returns 2, 1 or 0 for a positive, zero or negative left Perron product. The row is normalized. For a signed shift equivalence a single column tests the orientation. The primitive comparison also addresses singleton returns. The inverse-pencil condition and the integer test agree even when the proposed threshold is equal to the Perron value.

**Theorems**  
[`WilliamsSSE.Paper.Primitive.positive`](Paper/PrimitivePower.lean#L37) · [`WilliamsSSE.Paper.Primitive.twice`](Paper/PrimitivePower.lean#L56) · [`WilliamsSSE.Paper.Primitive.large`](Paper/PrimitiveCut.lean#L15) · [`WilliamsSSE.Paper.Primitive.quadratic_tail`](Paper/PrimitiveCut.lean#L77) · [`WilliamsSSE.Paper.Oscillation.normal`](Paper/PerronWeight.lean#L27)  
[`WilliamsSSE.Paper.PerronTest.above_iff`](Paper/PerronCompare.lean#L50) · [`WilliamsSSE.Paper.PerronTest.enclose`](Paper/PerronBisect.lean#L26) · [`WilliamsSSE.Paper.PerronTest.Approx.det`](Paper/PerronApproxDet.lean#L12) · [`WilliamsSSE.Paper.PerronTest.Approx.decide_sign`](Paper/PerronApproxBits.lean#L28) · [`WilliamsSSE.Paper.IntegralDet.determinant_eq`](Paper/DetAlgorithm.lean#L48)  
[`WilliamsSSE.Paper.IntegralDet.verified`](Paper/DetWork.lean#L62) · [`WilliamsSSE.Paper.Fast.Entries.det`](Paper/TimeCoeff.lean#L44) · [`WilliamsSSE.Paper.PerronTest.dot_test`](Paper/PerronDot.lean#L35) · [`WilliamsSSE.Paper.PerronTest.column_test`](Paper/PerronColumn.lean#L49) · [`WilliamsSSE.Paper.Fast.Perron.sign_eq`](Paper/TimePerronColumn.lean#L33)  
[`WilliamsSSE.Paper.Fast.Perron.primitive`](Paper/TimePerronColumn.lean#L42) · [`WilliamsSSE.Paper.Fast.Perron.by_bits`](Paper/TimePerron.lean#L51) · [`WilliamsSSE.Paper.Fast.Perron.sign_time`](Paper/TimePerron.lean#L53) · [`WilliamsSSE.Paper.Prescription.comparison`](Paper/ImageCompare.lean#L27) · [`WilliamsSSE.Paper.Fast.Stair.primitive_iff`](Paper/TimePrimitiveTest.lean#L36)  
[`WilliamsSSE.Paper.Fast.Stair.test_iff`](Paper/TimePrimitiveTest.lean#L67) · [`WilliamsSSE.Paper.PerronTest.inverse_solves`](Paper/PerronResolvent.lean#L13) · [`WilliamsSSE.Paper.PerronTest.inverse_positive`](Paper/PerronResolvent.lean#L17) · [`WilliamsSSE.Paper.PerronTest.inverse_iff`](Paper/PerronResolvent.lean#L21) · [`WilliamsSSE.Paper.PerronTest.test_inverse`](Paper/PerronResolvent.lean#L29)  

**Definitions and data**  
[`WilliamsSSE.Paper.Primitive.rounds`](Paper/PrimitiveCut.lean#L10) · [`WilliamsSSE.Paper.Oscillation.Normal`](Paper/PerronWeight.lean#L20) · [`WilliamsSSE.Paper.PerronTest.Approx`](Paper/PerronApprox.lean#L16)  

<a id="claim-20-general"></a>

### Section 20.4 · Signed stabilization, transient deletion and component queries

[TeX line 9401](pdf/sse-decidability-identification.tex#L9401) · [Lean statements](Statements.lean#L1966) · **Direct**

The equality of the labels after the order of A holds for any signed matrix X. The matching and realization reductions then use admissibility. The number of deletion rounds is bounded by the sum of the two orders.

**Theorems**  
[`WilliamsSSE.Paper.Prescription.admissible`](Paper/PrescribeReduce.lean#L13) · [`WilliamsSSE.Paper.Prescription.lift_iff`](Paper/PrescribeLag.lean#L24) · [`WilliamsSSE.Paper.Prescription.deletion_bound`](Paper/DeleteExact.lean#L16) · [`WilliamsSSE.Paper.Prescription.Growth.delete`](Paper/DeleteGrowth.lean#L51) · [`WilliamsSSE.Paper.Prescription.Stage.sizes`](Paper/DeleteUpdate.lean#L41)  
[`WilliamsSSE.Paper.Prescription.label_decreases`](Paper/PrescribeSignedLabels.lean#L17) · [`WilliamsSSE.Paper.Prescription.available`](Paper/PrescribeSupport.lean#L35) · [`WilliamsSSE.Paper.Prescription.early_label`](Paper/PrescribeSignedLabels.lean#L35) · [`WilliamsSSE.Paper.Prescription.transfer_eq`](Paper/PrescribeAdvance.lean#L21) · [`WilliamsSSE.Paper.Prescription.class_level`](Paper/PrescribeQuery.lean#L11)  
[`WilliamsSSE.Paper.Prescription.one_query`](Paper/PrescribeQuery.lean#L19) · [`WilliamsSSE.Paper.Prescription.representative_least`](Paper/PrescribeQuery.lean#L25) · [`Williams.PositiveDelay.computed_phases`](Solutions/Sol_WilliamsSSE_direct.lean#L12448) · [`WilliamsSSE.Paper.Prescription.period_cap`](Paper/DeleteSizes.lean#L29) · [`WilliamsSSE.Paper.Prescription.phase_power`](Paper/DeleteExact.lean#L28)  
[`WilliamsSSE.Paper.Prescription.diagonal`](Paper/PrescribeAdvance.lean#L32) · [`WilliamsSSE.Paper.Prescription.Admissible.corner`](Paper/PrescribeLag.lean#L27) · [`WilliamsSSE.Paper.Prescription.one_iff`](Paper/PrescribePhase.lean#L27) · [`WilliamsSSE.Paper.Prescription.classes_iff`](Paper/PrescribeComponents.lean#L21) · [`WilliamsSSE.Paper.Prescription.remove_iff`](Paper/PrescribeDelete.lean#L29)  
[`WilliamsSSE.Paper.Fast.Reduction.Problem.Sized.run`](Paper/TimeProblemRun.lean#L54) · [`WilliamsSSE.Paper.Fast.Reduction.Problem.computed`](Paper/TimeProblemRun.lean#L18) · [`WilliamsSSE.Paper.Fast.Reduction.Ready.remove`](Paper/TimeProblemRemove.lean#L31)  

<a id="claim-20-3"></a>

### Theorem 20.3 · Orbit entry in polynomial bit time and a uniform bound for a witness

[PDF p. 131](pdf/sse-decidability-identification.pdf#page=131) · [TeX line 9557](pdf/sse-decidability-identification.tex#L9557) · [Lean statements](Statements.lean#L1991) · **Direct**

The input is a nonnegative square and an integral column. An exponent of zero is allowed. A single polynomial works for the binary length of an exponent across all input orders. There is one deterministic local tape machine with a polynomial bound in the actual stream length.

**Theorems**  
[`WilliamsSSE.Paper.Orbit.Input.local_result`](Paper/OrbitLevel.lean#L15) · [`WilliamsSSE.Paper.Orbit.Input.criterion`](Paper/OrbitMatrix.lean#L35) · [`WilliamsSSE.Paper.Orbit.Input.full`](Paper/OrbitSynthesis.lean#L54) · [`WilliamsSSE.Paper.Orbit.Input.deadline`](Paper/OrbitMatrix.lean#L43) · [`WilliamsSSE.Paper.Orbit.stop_bits`](Paper/OrbitPolynomial.lean#L42)  
[`WilliamsSSE.Paper.Orbit.polynomial_polynomial`](Paper/CostOrbit.lean#L158) · [`WilliamsSSE.Paper.Orbit.orbit`](Paper/OrbitPolynomial.lean#L45) · [`WilliamsSSE.Paper.IntegerAlgorithm.orbitPossible_iff`](Paper/AlgorithmInput.lean#L37) · [`WilliamsSSE.Paper.Fast.orbit_injective`](Paper/TimeCodec.lean#L42) · [`WilliamsSSE.Paper.Fast.orbit_bits`](Paper/TimeOrbitSize.lean#L21)  
[`WilliamsSSE.Paper.Fast.Length.orbit_low`](Paper/TimeSignedLength.lean#L28) · [`WilliamsSSE.Paper.Fast.orbit_machine`](Paper/TimeOrbitInput.lean#L30) · [`WilliamsSSE.Paper.Fast.orbit_time`](Paper/TimeOrbitSize.lean#L30) · [`WilliamsSSE.Paper.Fast.Witness.orbit`](Paper/TimeWitnessExponent.lean#L25) · [`WilliamsSSE.Paper.Fast.orbit_local`](Paper/LocalBinaryTest.lean#L36)  

**Definitions and data**  
[`WilliamsSSE.Paper.Orbit.Input`](Paper/OrbitUniform.lean#L21) · [`WilliamsSSE.Paper.Orbit.Screen`](Paper/OrbitUniform.lean#L45) · [`WilliamsSSE.Paper.Fast.OrbitInput`](Paper/TimeOrbitInput.lean#L17) · [`WilliamsSSE.Paper.Fast.reachesCone`](Paper/TimeOrbitInput.lean#L20)  

<a id="claim-20-scalar"></a>

### Equation (20.3) · Extended positive limits on a returned component

[TeX line 9593](pdf/sse-decidability-identification.tex#L9593) · [Lean statements](Statements.lean#L2012) · **Direct**

At each return and residue the comparison assumes eventual nonnegativity at strictly lower ranks. The scalar is formed with a positive normalized left Perron row. A positive limit includes divergence to positive infinity.

**Theorems**  
[`WilliamsSSE.Paper.Orbit.positive_inside`](Paper/OrbitInside.lean#L30) · [`WilliamsSSE.Paper.Orbit.class_edge`](Paper/OrbitClass.lean#L43) · [`WilliamsSSE.Paper.Orbit.Below.subsequence`](Paper/OrbitDownstream.lean#L40) · [`WilliamsSSE.Paper.Orbit.Drift.rising`](Paper/OrbitDrift.lean#L47) · [`WilliamsSSE.Paper.Orbit.Rising.positive_iff`](Paper/OrbitDiverges.lean#L30)  
[`WilliamsSSE.Paper.Orbit.zero_criterion`](Paper/OrbitZero.lean#L17) · [`WilliamsSSE.Paper.Orbit.zeros`](Paper/OrbitZero.lean#L45) · [`WilliamsSSE.Paper.Orbit.phase_test`](Paper/OrbitPhase.lean#L14) · [`WilliamsSSE.Paper.Orbit.phase_limit`](Paper/OrbitPhaseLimit.lean#L16) · [`WilliamsSSE.Paper.Orbit.Input.phase_limit`](Paper/OrbitLocalLimit.lean#L17)  

**Definitions and data**  
[`WilliamsSSE.Paper.Orbit.Return`](Paper/OrbitDownstream.lean#L50) · [`WilliamsSSE.Paper.Orbit.phaseAt`](Paper/OrbitConvert.lean#L16) · [`WilliamsSSE.Paper.Orbit.scalarSeq`](Paper/OrbitConvert.lean#L18) · [`WilliamsSSE.Paper.Orbit.EventuallyNonnegative`](Paper/OrbitAcceptance.lean#L15) · [`WilliamsSSE.Paper.Orbit.EventuallyZero`](Paper/OrbitZero.lean#L13)  
[`WilliamsSSE.Paper.Orbit.PositiveLimit`](Paper/OrbitDiverges.lean#L19) · [`WilliamsSSE.Paper.Orbit.Accept`](Paper/OrbitAcceptance.lean#L17)  

<a id="claim-20-finite"></a>

### Equation (20.4) · The least recurrence, Lyapunov alternative and finite quotient

[TeX line 9667](pdf/sse-decidability-identification.tex#L9667) · [Lean statements](Statements.lean#L2031) · **Direct**

The least order can be zero. The two branches give the finite value or divergence. The decision uses only agreement on indices zero through twice the order bound.

**Theorems**  
[`WilliamsSSE.Paper.Orbit.Kills.least`](Paper/OrbitHankel.lean#L49) · [`WilliamsSSE.Paper.Orbit.Least.det`](Paper/OrbitHankel.lean#L66) · [`WilliamsSSE.Paper.Orbit.Recurs.singular`](Paper/OrbitRank.lean#L39) · [`WilliamsSSE.Paper.Orbit.Least.scan_eq`](Paper/OrbitRank.lean#L54) · [`WilliamsSSE.Paper.Orbit.Kills.read`](Paper/OrbitRank.lean#L70)  
[`WilliamsSSE.Paper.Orbit.Least.advance`](Paper/OrbitCompanion.lean#L39) · [`WilliamsSSE.Paper.Orbit.Least.represents`](Paper/OrbitCompanion.lean#L28) · [`WilliamsSSE.Paper.Orbit.Vanishes.test`](Paper/OrbitDefinite.lean#L43) · [`WilliamsSSE.Paper.Orbit.Test.excludes`](Paper/OrbitTest.lean#L22) · [`WilliamsSSE.Paper.Orbit.alternative`](Paper/OrbitPole.lean#L51)  
[`WilliamsSSE.Paper.Orbit.criterion`](Paper/OrbitTest.lean#L44) · [`WilliamsSSE.Paper.Orbit.denominator`](Paper/OrbitConstant.lean#L25) · [`WilliamsSSE.Paper.Orbit.conserved`](Paper/OrbitConstant.lean#L43) · [`WilliamsSSE.Paper.Orbit.corrected_limit`](Paper/OrbitConstant.lean#L61) · [`WilliamsSSE.Paper.Orbit.limit_real`](Paper/OrbitRealValue.lean#L18)  
[`WilliamsSSE.Paper.Orbit.Least.limit_quotient`](Paper/OrbitBorder.lean#L38) · [`WilliamsSSE.Paper.Orbit.limits`](Paper/OrbitScalarLimits.lean#L18) · [`WilliamsSSE.Paper.Orbit.inspect_limit`](Paper/OrbitScalarLimits.lean#L28) · [`WilliamsSSE.Paper.Orbit.inspect_eq`](Paper/OrbitRead.lean#L34)  

**Definitions and data**  
[`WilliamsSSE.Paper.Orbit.Test`](Paper/OrbitDefinite.lean#L41)  

<a id="claim-20-separate"></a>

### Section 20.5, algebraic bounds · Exact arithmetic and root separation in the scalar test

[TeX line 9676](pdf/sse-decidability-identification.tex#L9676) · [Lean statements](Statements.lean#L2053) · **Combined**

Eigenline representatives bound determinants and quotients. Scaled observations allow integer sign tests, including the leading minors of the unique Hermitian solution. Horner evaluation gives the explicit entry bound H₀(1+eM)ᵘ. A determinant and its reciprocal are controlled on the same eigenline, including the constant polynomial case.

**Theorems**  
[`WilliamsSSE.Paper.Orbit.integer_lower`](Paper/OrbitIntegerRoot.lean#L23) · [`WilliamsSSE.Paper.Orbit.spectral_upper`](Paper/OrbitRoots.lean#L48) · [`WilliamsSSE.Paper.Orbit.Rep.tensor`](Paper/OrbitTensor.lean#L23) · [`WilliamsSSE.Paper.Orbit.Rep.normSquare`](Paper/OrbitTensor.lean#L53) · [`WilliamsSSE.Paper.Orbit.Rep.distance`](Paper/OrbitTensor.lean#L58)  
[`WilliamsSSE.Paper.Orbit.ratio_gap`](Paper/OrbitGap.lean#L27) · [`WilliamsSSE.Paper.Orbit.split_spectrum`](Paper/OrbitSplit.lean#L49) · [`WilliamsSSE.Paper.Orbit.normal_row`](Paper/OrbitNormal.lean#L62) · [`WilliamsSSE.Paper.Orbit.record`](Paper/OrbitData.lean#L30) · [`WilliamsSSE.Paper.Orbit.Recorded.limit_low`](Paper/OrbitDenominator.lean#L58)  
[`WilliamsSSE.Paper.Orbit.Recorded.control`](Paper/OrbitControl.lean#L21) · [`WilliamsSSE.Paper.Orbit.data`](Paper/OrbitCriterion.lean#L16) · [`WilliamsSSE.Paper.Orbit.principal`](Paper/OrbitPrincipal.lean#L54) · [`WilliamsSSE.Paper.PerronTest.unique_sol`](Paper/LyapUnique.lean#L13) · [`WilliamsSSE.Paper.PerronTest.unique_hermitian`](Paper/LyapUnique.lean#L34)  
[`WilliamsSSE.Paper.PerronTest.solution_approx`](Paper/LyapSolution.lean#L17) · [`WilliamsSSE.Paper.PerronTest.stability_iff`](Paper/LyapTest.lean#L39) · [`WilliamsSSE.Paper.PerronTest.Observed.border_det`](Paper/MomentBorder.lean#L30) · [`WilliamsSSE.Paper.PerronTest.Observed.judge_iff`](Paper/MomentJudge.lean#L24) · [`WilliamsSSE.Paper.PerronTest.scalar_test`](Paper/PerronSampleBits.lean#L49)  
[`WilliamsSSE.Paper.IntegerAlgorithm.assess_eq`](Paper/AlgorithmTables.lean#L43) · [`WilliamsSSE.Paper.IntegerAlgorithm.compute_eq`](Paper/AlgorithmScalar.lean#L23) · [`WilliamsSSE.Paper.Orbit.lower`](Paper/OrbitIntegerRoot.lean#L34) · [`WilliamsSSE.Paper.Orbit.eigen_bounds`](Paper/OrbitPolynomialBound.lean#L22) · [`WilliamsSSE.Paper.Orbit.Coefficients.tail`](Paper/OrbitPolynomialBound.lean#L15)  
[`WilliamsSSE.Paper.Orbit.Rep.polynomial`](Paper/OrbitPolynomialBound.lean#L30) · [`WilliamsSSE.Paper.Orbit.Rep.mul`](Paper/OrbitRepresent.lean#L51) · [`WilliamsSSE.Paper.Orbit.Rep.det`](Paper/OrbitDeterminant.lean#L16) · [`WilliamsSSE.Paper.Orbit.Rep.polynomial_matrix`](Paper/OrbitRatioBound.lean#L14) · [`WilliamsSSE.Paper.Orbit.Rep.quotient`](Paper/OrbitRatio.lean#L16)  
[`WilliamsSSE.Paper.Orbit.Rep.quotient_low`](Paper/OrbitRatio.lean#L23) · [`WilliamsSSE.Paper.Orbit.Rep.ratio_bounds`](Paper/OrbitRatioBound.lean#L20) · [`WilliamsSSE.Paper.Orbit.ratio_test`](Paper/OrbitRatioBound.lean#L27)  

**Definitions and data**  
[`WilliamsSSE.Paper.Orbit.Height`](Paper/OrbitIntegerRoot.lean#L15) · [`WilliamsSSE.Paper.Orbit.radius`](Paper/OrbitIntegerRoot.lean#L31) · [`WilliamsSSE.Paper.Orbit.reciprocal`](Paper/OrbitIntegerRoot.lean#L32) · [`WilliamsSSE.Paper.Orbit.Coefficients`](Paper/OrbitPolynomialBound.lean#L12) · [`WilliamsSSE.Paper.Orbit.detCost`](Paper/OrbitDeterminant.lean#L14)  
[`WilliamsSSE.Paper.Orbit.polyCost`](Paper/OrbitRatioBound.lean#L12)  

<a id="claim-20-past"></a>

### Equation (20.5) · Past mass and quantitative crossing times

[TeX line 9822](pdf/sse-decidability-identification.tex#L9822) · [Lean statements](Statements.lean#L2094) · **Direct**

The one-half inequality uses the two separate root counts. The stable and divergent cases use the printed crossing times. A common bound in the dimension then suffices for the decision proof.

**Theorems**  
[`WilliamsSSE.Paper.Orbit.backward`](Paper/OrbitReverse.lean#L41) · [`WilliamsSSE.Paper.Orbit.moment`](Paper/OrbitTail.lean#L17) · [`WilliamsSSE.Paper.Orbit.unweighted`](Paper/OrbitTail.lean#L41) · [`WilliamsSSE.Paper.Orbit.unsteady`](Paper/OrbitStride.lean#L53) · [`WilliamsSSE.Paper.Orbit.averaged`](Paper/OrbitSum.lean#L42)  
[`WilliamsSSE.Paper.Orbit.transfer`](Paper/OrbitAverage.lean#L18) · [`WilliamsSSE.Paper.Orbit.spacing_bound`](Paper/OrbitPast.lean#L22) · [`WilliamsSSE.Paper.Orbit.Controlled.past`](Paper/OrbitPast.lean#L37) · [`WilliamsSSE.Paper.Orbit.weights_bound`](Paper/OrbitAdjugate.lean#L34) · [`WilliamsSSE.Paper.Orbit.persistent`](Paper/OrbitAdjugate.lean#L47)  
[`WilliamsSSE.Paper.Orbit.inverse_formula`](Paper/OrbitExactRecovery.lean#L40) · [`WilliamsSSE.Paper.Orbit.Controlled.dense`](Paper/OrbitExactRecovery.lean#L43) · [`WilliamsSSE.Paper.Orbit.Persistent.repeat`](Paper/OrbitGrowing.lean#L15) · [`WilliamsSSE.Paper.Orbit.Controlled.fill`](Paper/OrbitExactCrossing.lean#L21) · [`WilliamsSSE.Paper.Orbit.Controlled.divergent_time`](Paper/OrbitExactCrossing.lean#L39)  
[`WilliamsSSE.Paper.Orbit.Controlled.stable_time`](Paper/OrbitExactRecovery.lean#L33) · [`WilliamsSSE.Paper.Orbit.Controlled.delay`](Paper/OrbitDelay.lean#L36) · [`WilliamsSSE.Paper.Orbit.Controlled.polynomial`](Paper/OrbitBits.lean#L45)  

**Definitions and data**  
[`WilliamsSSE.Paper.Orbit.spacings`](Paper/OrbitPast.lean#L20) · [`WilliamsSSE.Paper.Orbit.future`](Paper/OrbitExactCrossing.lean#L18)  

<a id="claim-20-mixing"></a>

### Section 20.5, lifting and iteration · Contraction, positive columns and rank induction

[TeX line 9844](pdf/sse-decidability-identification.tex#L9844) · [Lean statements](Statements.lean#L2116) · **Combined**

The contraction is expressed by an enclosing interval in coordinates divided by the positive right vector. The iteration bound is uniform in the number of return lengths and residues.

**Theorems**  
[`WilliamsSSE.Paper.Oscillation.Data.lower`](Paper/Oscillation.lean#L27) · [`WilliamsSSE.Paper.Oscillation.Data.upper`](Paper/Oscillation.lean#L46) · [`WilliamsSSE.Paper.Oscillation.Data.contract`](Paper/Oscillation.lean#L55) · [`WilliamsSSE.Paper.Oscillation.decay`](Paper/Decay.lean#L39) · [`WilliamsSSE.Paper.Orbit.positive_observation`](Paper/OrbitStrict.lean#L50)  
[`WilliamsSSE.Paper.Orbit.reaches`](Paper/OrbitStrict.lean#L29) · [`WilliamsSSE.Paper.Orbit.crossing_positive`](Paper/OrbitFinish.lean#L18) · [`WilliamsSSE.Paper.Orbit.phase_complete`](Paper/OrbitFinish.lean#L41) · [`WilliamsSSE.Paper.Orbit.finish_scale`](Paper/OrbitMultiplier.lean#L36) · [`WilliamsSSE.Paper.Orbit.depth_le`](Paper/OrbitPaths.lean#L39)  
[`WilliamsSSE.Paper.Orbit.Below.transient`](Paper/OrbitDownstream.lean#L53) · [`WilliamsSSE.Paper.Orbit.Input.raise`](Paper/OrbitSynthesis.lean#L31) · [`WilliamsSSE.Paper.Orbit.Input.rate`](Paper/OrbitSynthesis.lean#L41) · [`WilliamsSSE.Paper.Orbit.Input.full`](Paper/OrbitSynthesis.lean#L54)  

**Definitions and data**  
[`WilliamsSSE.Paper.Orbit.stop`](Paper/OrbitSynthesis.lean#L52)  

<a id="claim-20-4"></a>

### Corollary 20.4 · Polynomial decision for the existence of a nonnegative forward delay and a positive lag

[PDF p. 135](pdf/sse-decidability-identification.pdf#page=135) · [TeX line 9876](pdf/sse-decidability-identification.tex#L9876) · [Lean statements](Statements.lean#L2133) · **Direct**

The simultaneous polynomial bounds the sum of the two binary lengths. For H equal to two to the t, the size L is t + 16 in both examples. Both minima are stated with positive lag. The positive-lag decision also has a local tape implementation over the binary input.

**Theorems**  
[`WilliamsSSE.Paper.PosLag.At.clear`](Paper/PosLagRequest.lean#L24) · [`WilliamsSSE.Paper.PosLag.At.signed`](Paper/PosLagRequest.lean#L36) · [`WilliamsSSE.Paper.PosLag.choose_pivot`](Paper/PosLagReverse.lean#L26) · [`WilliamsSSE.Paper.PosLag.PivotData.signed`](Paper/PosLagReverse.lean#L39) · [`WilliamsSSE.Paper.PosLag.criterion`](Paper/PosLagTest.lean#L26)  
[`WilliamsSSE.Paper.PosLag.bounded`](Paper/PosLagBits.lean#L25) · [`WilliamsSSE.Paper.PosLag.designated`](Paper/PosLagTest.lean#L47) · [`WilliamsSSE.Paper.IntegerAlgorithm.lagPossible_iff`](Paper/AlgorithmInput.lean#L30) · [`WilliamsSSE.Paper.Fast.lag_time`](Paper/TimeLagInput.lean#L36) · [`WilliamsSSE.Paper.Fast.Length.lag_bits`](Paper/TimeByLength.lean#L17)  
[`WilliamsSSE.Paper.Fast.Witness.delay_lag`](Paper/TimeWitnessLag.lean#L23) · [`WilliamsSSE.Paper.Words.Delay.Shear.exact_range`](Paper/DelayShear.lean#L41) · [`WilliamsSSE.Paper.Fast.Witness.shear_size`](Paper/TimeShearSize.lean#L17) · [`WilliamsSSE.Paper.Fast.Witness.shear_delays`](Paper/TimeShearSize.lean#L26) · [`WilliamsSSE.Paper.Fast.Witness.shear_lags`](Paper/TimeShearSize.lean#L34)  
[`WilliamsSSE.Paper.Fast.Witness.exponential`](Paper/TimeShearSize.lean#L42) · [`WilliamsSSE.Paper.Fast.lag_local`](Paper/LocalBinaryAlgorithms.lean#L12)  

**Definitions and data**  
[`WilliamsSSE.Paper.PosLag.At`](Paper/PosLagRequest.lean#L13) · [`WilliamsSSE.Paper.PosLag.Possible`](Paper/PosLagRequest.lean#L17) · [`WilliamsSSE.Paper.Fast.lagged`](Paper/TimeLagInput.lean#L33)  

<a id="claim-20-5"></a>

### Proposition 20.5 · An exponential minimum lag and minimum length

[PDF p. 136](pdf/sse-decidability-identification.pdf#page=136) · [TeX line 9957](pdf/sse-decidability-identification.tex#L9957) · [Lean statements](Statements.lean#L2155) · **Direct**

The full family has minimum h + a(2ᵗ − 1). The binary examples take h and a equal to one. Entropy uses the actual language of the two-sided edge shift. Parallel edges are distinguished in the general block-count formula.

**Theorems**  
[`WilliamsSSE.Paper.Words.Long.full`](Paper/LongGraph.lean#L38) · [`WilliamsSSE.Paper.Words.Long.loops`](Paper/LongLevels.lean#L53) · [`WilliamsSSE.Paper.Words.Long.path_series`](Paper/LongPathCount.lean#L27) · [`WilliamsSSE.Paper.Words.Long.shape`](Paper/LongRows.lean#L52) · [`WilliamsSSE.Paper.Words.Long.row_coefficients`](Paper/LongVertexRow.lean#L30)  
[`WilliamsSSE.Paper.Words.Long.force`](Paper/LongLower.lean#L26) · [`WilliamsSSE.Paper.Words.Long.lower`](Paper/LongLower.lean#L49) · [`WilliamsSSE.Paper.Words.Long.remove_rs`](Paper/LongStep.lean#L27) · [`WilliamsSSE.Paper.Words.Long.remove_sr`](Paper/LongStep.lean#L45) · [`WilliamsSSE.Paper.Words.Long.short`](Paper/LongBase.lean#L20)  
[`WilliamsSSE.Paper.Words.Long.upper`](Paper/LongBase.lean#L49) · [`WilliamsSSE.Paper.Words.Long.base_growth`](Paper/ExactLength.lean#L25) · [`WilliamsSSE.Paper.Words.Long.shifted_entries`](Paper/LongBlockBound.lean#L12) · [`WilliamsSSE.Paper.Words.Long.shifted_blocks`](Paper/LongBlockBound.lean#L27) · [`WilliamsSSE.Paper.Words.Language.block_count`](Paper/LanguageEntropy.lean#L23)  
[`WilliamsSSE.Paper.Words.Long.language_entropy`](Paper/LongEntropy.lean#L13) · [`WilliamsSSE.Paper.Words.Long.exact_paths`](Paper/ExactLength.lean#L43) · [`WilliamsSSE.Paper.Words.Long.exponential`](Paper/ExactLength.lean#L57)  

**Definitions and data**  
[`WilliamsSSE.Paper.Words.Long.G`](Paper/LongGraph.lean#L18) · [`WilliamsSSE.Paper.Words.Language.Legal`](Paper/LanguageBiInfinite.lean#L11) · [`WilliamsSSE.Paper.Words.Language.blocks`](Paper/LanguageBiInfinite.lean#L13) · [`WilliamsSSE.Paper.Words.Language.EntropyZero`](Paper/LanguageEntropy.lean#L27)  

<a id="claim-20-6"></a>

### Theorem 20.6 · All pairs of products for a word of given length

[PDF p. 138](pdf/sse-decidability-identification.pdf#page=138) · [TeX line 10037](pdf/sse-decidability-identification.tex#L10037) · [Lean statements](Statements.lean#L2179) · **Direct**

The finite union is a finset of pairs consisting of a base and a finite set of directions. The output coordinates are the two matrices. Given any listed family and natural coefficients, produce returns a valid word with exactly the indicated length and pair.

**Theorems**  
[`WilliamsSSE.Paper.Strip.diagrams`](Paper/StripExact.lean#L57) · [`WilliamsSSE.Paper.Strip.limited`](Paper/StripLimit.lean#L80) · [`WilliamsSSE.Paper.Strip.Pattern.families_iff`](Paper/StripFamilies.lean#L64) · [`WilliamsSSE.Paper.LinearSets.Form.push_iff`](Paper/LinearForm.lean#L53) · [`WilliamsSSE.Paper.LinearSets.solve_iff`](Paper/LinearSolve.lean#L42)  
[`WilliamsSSE.Paper.Strip.semilinear`](Paper/Semilinear.lean#L24) · [`WilliamsSSE.Paper.LinearSets.Span.linear`](Paper/LinearSpan.lean#L32) · [`WilliamsSSE.Paper.Words.unique_pair`](Paper/WordPair.lean#L16) · [`WilliamsSSE.Paper.Words.recovered`](Paper/WordCheck.lean#L70) · [`WilliamsSSE.Paper.Words.represented`](Paper/WordPoint.lean#L19)  
[`WilliamsSSE.Paper.Words.produce_spec`](Paper/WordPoint.lean#L35) · [`WilliamsSSE.Paper.Words.exact_pair`](Paper/WordSemilinear.lean#L16)  

**Definitions and data**  
[`WilliamsSSE.Paper.Words.Products`](Paper/Products.lean#L15) · [`WilliamsSSE.Paper.Strip.Diagram`](Paper/StripShape.lean#L16) · [`WilliamsSSE.Paper.Strip.ceiling`](Paper/StripLimit.lean#L20) · [`WilliamsSSE.Paper.Strip.Pattern.families`](Paper/StripFamilies.lean#L59) · [`WilliamsSSE.Paper.Strip.listings`](Paper/Semilinear.lean#L12)  
[`WilliamsSSE.Paper.Strip.productsAt`](Paper/Semilinear.lean#L16) · [`WilliamsSSE.Paper.Words.inspect`](Paper/WordCheck.lean#L13) · [`WilliamsSSE.Paper.Words.familyPoint`](Paper/WordPoint.lean#L16) · [`WilliamsSSE.Paper.Words.produce`](Paper/WordPoint.lean#L31)  

<a id="claim-20-strip"></a>

### Equation (20.6) · Level graphs, boundary products and retention

[TeX line 10059](pdf/sse-decidability-identification.tex#L10059) · [Lean statements](Statements.lean#L2202) · **Direct**

The single matrix equality is the balance equation at every interior level, together with the two endpoint equations. The inclusions pick out the boundary coordinates.

**Theorems**  
[`WilliamsSSE.Paper.Strip.Diagram.balance`](Paper/StripShape.lean#L27) · [`WilliamsSSE.Paper.Strip.diagrams`](Paper/StripExact.lean#L57) · [`WilliamsSSE.Paper.Strip.Diagram.products`](Paper/StripSegment.lean#L55) · [`WilliamsSSE.Paper.Strip.Marks.trim_front`](Paper/StripTrim.lean#L61) · [`WilliamsSSE.Paper.Strip.Marks.trim_rear`](Paper/StripTrim.lean#L67)  
[`WilliamsSSE.Paper.Strip.Marks.active_all`](Paper/StripTrim.lean#L58) · [`WilliamsSSE.Paper.Strip.Marks.next`](Paper/StripMarks.lean#L22)  

**Definitions and data**  
[`WilliamsSSE.Paper.Strip.Diagram`](Paper/StripShape.lean#L16) · [`WilliamsSSE.Paper.Strip.Diagram.front`](Paper/StripShape.lean#L33) · [`WilliamsSSE.Paper.Strip.Diagram.rear`](Paper/StripShape.lean#L34) · [`WilliamsSSE.Paper.Strip.Diagram.push`](Paper/StripPush.lean#L49) · [`WilliamsSSE.Paper.Strip.Marks.trim`](Paper/StripTrim.lean#L19)  

<a id="claim-20-return"></a>

### Section 20.7, return bounds · Bounds from a return to one side or the other

[TeX line 10078](pdf/sse-decidability-identification.tex#L10078) · [Lean statements](Statements.lean#L2216) · **Combined**

The two pure directions commute after cropping to the vertices with disjoint boundary labels. A path of length d on these vertices forces d + 2 at most the length of the word.

**Theorems**  
[`WilliamsSSE.Paper.Strip.Diagram.bounce`](Paper/StripPower.lean#L73) · [`WilliamsSSE.Paper.Strip.Diagram.returns`](Paper/StripPower.lean#L80) · [`WilliamsSSE.Paper.Strip.Diagram.charge_sum`](Paper/StripMeasure.lean#L30) · [`WilliamsSSE.Paper.Strip.Diagram.vertex_bound`](Paper/StripMeasure.lean#L44) · [`WilliamsSSE.Paper.Strip.Diagram.up_bound`](Paper/StripMeasure.lean#L57)  
[`WilliamsSSE.Paper.Strip.Diagram.down_bound`](Paper/StripMeasure.lean#L76) · [`WilliamsSSE.Paper.Strip.Marks.light_commute`](Paper/StripShort.lean#L83) · [`WilliamsSSE.Paper.Strip.reorder`](Paper/StripShort.lean#L32) · [`WilliamsSSE.Paper.Strip.short_route`](Paper/StripShort.lean#L51) · [`WilliamsSSE.Paper.Strip.Marks.bound_light`](Paper/StripShort.lean#L91)  
[`WilliamsSSE.Paper.Strip.Marks.small_rank`](Paper/StripStage.lean#L31) · [`WilliamsSSE.Paper.Strip.Marks.increase`](Paper/StripStage.lean#L36)  

**Definitions and data**  
[`WilliamsSSE.Paper.Strip.Diagram.go`](Paper/StripPower.lean#L31) · [`WilliamsSSE.Paper.Strip.Diagram.come`](Paper/StripPower.lean#L32) · [`WilliamsSSE.Paper.Strip.Diagram.flip`](Paper/StripShape.lean#L63) · [`WilliamsSSE.Paper.Strip.Diagram.dual`](Paper/StripPower.lean#L16)  

<a id="claim-20-cone"></a>

### Section 20.7, bounded generation · The stated recursion for a finite box of integral solutions

[TeX line 10115](pdf/sse-decidability-identification.tex#L10115) · [Lean statements](Statements.lean#L2234) · **Direct**

The cap bounds each coordinate of the generators. The dimension and the number of equations are upper bounds. The empty system and the zero-dimensional cone are included.

**Theorems**  
[`WilliamsSSE.Paper.Cone.small_pair`](Paper/ConeChunk.lean#L15) · [`WilliamsSSE.Paper.Cone.positive_chunk`](Paper/ConeChunk.lean#L47) · [`WilliamsSSE.Paper.Cone.chunk`](Paper/ConeChunk.lean#L67) · [`WilliamsSSE.Paper.Cone.build`](Paper/ConeInduction.lean#L18) · [`WilliamsSSE.Paper.Cone.adjoin`](Paper/ConeBasis.lean#L18)  
[`WilliamsSSE.Paper.Cone.bounded`](Paper/ConeBasis.lean#L74)  

**Definitions and data**  
[`WilliamsSSE.Paper.Cone.value`](Paper/ConeWeight.lean#L13) · [`WilliamsSSE.Paper.Cone.singleCap`](Paper/ConeWeight.lean#L31) · [`WilliamsSSE.Paper.Cone.solves`](Paper/ConeInduction.lean#L42) · [`WilliamsSSE.Paper.Cone.mix`](Paper/ConeMix.lean#L14) · [`WilliamsSSE.Paper.Cone.Made`](Paper/ConeMix.lean#L78)  
[`WilliamsSSE.Paper.Cone.next`](Paper/ConeBasis.lean#L14) · [`WilliamsSSE.Paper.Cone.cap`](Paper/ConeBasis.lean#L45)  

<a id="claim-20-split"></a>

### Section 20.7, vertex splitting · Splitting the intermediate vertices with bounded columns

[TeX line 10151](pdf/sse-decidability-identification.tex#L10151) · [Lean statements](Statements.lean#L2249) · **Combined**

A patch gives the rectangular multiplicity matrix and both column factors. Its balance, size and product equations permit iteration starting with the sum of the two return bounds.

**Theorems**  
[`WilliamsSSE.Paper.Strip.Layered.expansion`](Paper/StripEquations.lean#L69) · [`WilliamsSSE.Paper.Strip.Layered.patch_exists`](Paper/StripPatch.lean#L60) · [`WilliamsSSE.Paper.Strip.Layered.Patch.count_new`](Paper/StripAdvance.lean#L28) · [`WilliamsSSE.Paper.Strip.Layered.Patch.facR`](Paper/StripFactor.lean#L52) · [`WilliamsSSE.Paper.Strip.Layered.Patch.facS`](Paper/StripFactor.lean#L55)  
[`WilliamsSSE.Paper.Strip.Layered.Patch.balanced`](Paper/StripRebuild.lean#L36) · [`WilliamsSSE.Paper.Strip.Layered.Patch.keeps_front`](Paper/StripEnds.lean#L30) · [`WilliamsSSE.Paper.Strip.Layered.Patch.keeps_rear`](Paper/StripEnds.lean#L36) · [`WilliamsSSE.Paper.Strip.Layered.run`](Paper/StripLimit.lean#L66) · [`WilliamsSSE.Paper.Strip.limited`](Paper/StripLimit.lean#L80)  

**Definitions and data**  
[`WilliamsSSE.Paper.Strip.budget`](Paper/StripMeasure.lean#L14) · [`WilliamsSSE.Paper.Strip.cost`](Paper/StripMarks.lean#L14) · [`WilliamsSSE.Paper.Strip.Layered.columnCap`](Paper/StripSize.lean#L53) · [`WilliamsSSE.Paper.Strip.Layered.layerCap`](Paper/StripSize.lean#L54) · [`WilliamsSSE.Paper.Strip.Layered.enlarge`](Paper/StripSize.lean#L55)  
[`WilliamsSSE.Paper.Strip.schedule`](Paper/StripLimit.lean#L16) · [`WilliamsSSE.Paper.Strip.ceiling`](Paper/StripLimit.lean#L20) · [`WilliamsSSE.Paper.Strip.Layered.limit`](Paper/StripLimit.lean#L45)  

<a id="claim-20-affine"></a>

### Section 20.7, final system · Evaluation of the remaining variable arrows and the homogeneous slice

[TeX line 10231](pdf/sse-decidability-identification.tex#L10231) · [Lean statements](Statements.lean#L2269) · **Combined**

The two classes of labels ensure that a product of two variable terms is zero. Homogenization and slicing at one turn the nonnegative solution set into a finite list of translates.

**Theorems**  
[`WilliamsSSE.Paper.Strip.Arrow.mul_eval`](Paper/StripAffine.lean#L67) · [`WilliamsSSE.Paper.Strip.Arrow.power_eval`](Paper/StripAffine.lean#L90) · [`WilliamsSSE.Paper.Strip.Limited.captures`](Paper/StripEncode.lean#L76) · [`WilliamsSSE.Paper.Strip.Pattern.equates`](Paper/StripFamilies.lean#L52) · [`WilliamsSSE.Paper.Strip.Pattern.out_eval`](Paper/StripFamilies.lean#L48)  
[`WilliamsSSE.Paper.LinearSets.generated`](Paper/LinearSystem.lean#L54) · [`WilliamsSSE.Paper.LinearSets.slice_iff`](Paper/LinearSlice.lean#L48) · [`WilliamsSSE.Paper.LinearSets.Form.push_iff`](Paper/LinearForm.lean#L53) · [`WilliamsSSE.Paper.LinearSets.solve_iff`](Paper/LinearSolve.lean#L42) · [`WilliamsSSE.Paper.Strip.Pattern.sound`](Paper/StripPattern.lean#L124)  
[`WilliamsSSE.Paper.Strip.Pattern.families_iff`](Paper/StripFamilies.lean#L64)  

**Definitions and data**  
[`WilliamsSSE.Paper.Strip.Arrow.mul`](Paper/StripAffine.lean#L54) · [`WilliamsSSE.Paper.Strip.Limited.frame`](Paper/StripEncode.lean#L20)  

<a id="claim-20-7"></a>

### Corollary 20.7 · A shortest word and the least delay at that length

[PDF p. 141](pdf/sse-decidability-identification.pdf#page=141) · [TeX line 10257](pdf/sse-decidability-identification.tex#L10257) · [Lean statements](Statements.lean#L2284) · **Direct**

The optional result uses none for infinity. For a prescribed rectangle the result pairs a delay with the word. Every competing word has greater length or equal length with at least that delay.

**Theorems**  
[`WilliamsSSE.Paper.Words.Delay.delay_none`](Paper/DelayTest.lean#L64) · [`WilliamsSSE.Paper.Words.Delay.delay_some`](Paper/DelayTest.lean#L68) · [`WilliamsSSE.Paper.Recognize.general_lengths`](Paper/OracleTotal.lean#L60) · [`WilliamsSSE.Paper.Recognize.at_some_length`](Paper/OracleComplete.lean#L36) · [`WilliamsSSE.Paper.Words.shortest_none`](Paper/WordShortest.lean#L35)  
[`WilliamsSSE.Paper.Words.shortest_ok`](Paper/WordShortest.lean#L40) · [`WilliamsSSE.Paper.Words.Delay.shortestFor_none`](Paper/WordMinimum.lean#L39) · [`WilliamsSSE.Paper.Words.Delay.shortestFor_ok`](Paper/WordMinimum.lean#L45) · [`WilliamsSSE.Paper.Words.Delay.earlier_than`](Paper/WordMinimum.lean#L63)  

**Definitions and data**  
[`WilliamsSSE.Paper.Words.productsDec`](Paper/WordDecisions.lean#L35) · [`WilliamsSSE.Paper.Words.forwardDec`](Paper/WordDecisions.lean#L58) · [`WilliamsSSE.Paper.Words.lengthDec`](Paper/WordDecisions.lean#L67) · [`WilliamsSSE.Paper.Words.Delay.fitsDec`](Paper/DelayTest.lean#L33) · [`WilliamsSSE.Paper.Words.Delay.possibleDec`](Paper/DelayTest.lean#L58)  
[`WilliamsSSE.Paper.Words.shortest`](Paper/WordShortest.lean#L29) · [`WilliamsSSE.Paper.Words.Delay.Prescribes`](Paper/WordMinimum.lean#L12) · [`WilliamsSSE.Paper.Words.Delay.shortestFor`](Paper/WordMinimum.lean#L29)  

<a id="claim-20-inverse"></a>

### Equation (20.7) · Stable recovery and a finite search interval at prescribed length

[TeX line 10281](pdf/sse-decidability-identification.tex#L10281) · [Lean statements](Statements.lean#L2303) · **Direct**

The recovery identity applies to any scaled inner inverse. The length bound concerns the search interval obtained from the selected minor. The polynomial takes the word length itself plus the input size as its argument.

**Theorems**  
[`WilliamsSSE.Paper.Words.Delay.At.clears`](Paper/DelayStable.lean#L25) · [`WilliamsSSE.Paper.Words.Delay.At.recovers`](Paper/DelayStable.lean#L36) · [`WilliamsSSE.Paper.Words.Delay.At.inverse`](Paper/DelayStable.lean#L43) · [`WilliamsSSE.Paper.Words.Delay.At.evaluate`](Paper/DelayStable.lean#L54) · [`WilliamsSSE.Paper.Words.Delay.At.small`](Paper/DelayStable.lean#L63)  
[`WilliamsSSE.Paper.Words.Delay.estimate`](Paper/DelayCutoff.lean#L14) · [`WilliamsSSE.Paper.Words.Delay.monotone`](Paper/DelayPump.lean#L70) · [`WilliamsSSE.Paper.Words.Delay.earlier_power`](Paper/DelayGrowth.lean#L12) · [`WilliamsSSE.Paper.Words.Delay.Early.bound`](Paper/DelayGrowth.lean#L54) · [`WilliamsSSE.Paper.Words.Delay.least_below`](Paper/DelayRange.lean#L23)  
[`WilliamsSSE.Paper.Words.Delay.range_iff`](Paper/DelayRange.lean#L34) · [`WilliamsSSE.Paper.Pivot.sharp_minor`](Paper/MinorSharp.lean#L29) · [`WilliamsSSE.Paper.Pivot.sharp_selected`](Paper/MinorSharp.lean#L42) · [`WilliamsSSE.Paper.Words.Delay.byMinor_iff`](Paper/DelayRange.lean#L42) · [`WilliamsSSE.Paper.Words.Delay.byMinor_bits`](Paper/DelayRangeBits.lean#L28)  
[`WilliamsSSE.Paper.Fast.Witness.search_limit`](Paper/TimeDelayRange.lean#L30)  

**Definitions and data**  
[`WilliamsSSE.Paper.Words.Delay.stationary`](Paper/DelayStable.lean#L14) · [`WilliamsSSE.Paper.Words.Delay.period`](Paper/DelayCutoff.lean#L37) · [`WilliamsSSE.Paper.Words.Delay.searchLimit`](Paper/DelayRange.lean#L20)  

<a id="claim-20-8"></a>

### Corollary 20.8 · Enumerating nonzero outer terms and the finite product set

[PDF p. 142](pdf/sse-decidability-identification.pdf#page=142) · [TeX line 10345](pdf/sse-decidability-identification.tex#L10345) · [Lean statements](Statements.lean#L2324) · **Direct**

With a proper right endpoint the recursion tests properness of every factor pair. For a proper left endpoint it reverses the order and swaps the products. The argument also handles empty sums.

**Theorems**  
[`WilliamsSSE.Paper.Words.outer_sum`](Paper/WordOuter.lean#L26) · [`WilliamsSSE.Paper.Words.proper_iff`](Paper/WordOuter.lean#L30) · [`WilliamsSSE.Paper.Words.Proper.bounds`](Paper/ProperSize.lean#L44) · [`WilliamsSSE.Paper.Words.Proper.maximum`](Paper/WordOuter.lean#L43) · [`WilliamsSSE.Paper.Words.Closed.forward`](Paper/TrimStep.lean#L62)  
[`WilliamsSSE.Paper.Words.Closed.reverse`](Paper/TrimStep.lean#L74) · [`WilliamsSSE.Paper.Words.boundary_returns`](Paper/WordSupport.lean#L14) · [`WilliamsSSE.Paper.Words.boundary_support`](Paper/WordSupport.lean#L25) · [`WilliamsSSE.Paper.Words.Products.trim`](Paper/TrimWord.lean#L76) · [`WilliamsSSE.Paper.Words.reduced_sound`](Paper/WordReduced.lean#L33)  
[`WilliamsSSE.Paper.Words.reduced_complete`](Paper/WordReduced.lean#L45) · [`WilliamsSSE.Paper.Words.reduced_right`](Paper/WordEssential.lean#L14) · [`WilliamsSSE.Paper.Words.reduced_left`](Paper/WordEssential.lean#L18) · [`WilliamsSSE.Paper.Words.essential_iff`](Paper/WordEssential.lean#L25) · [`WilliamsSSE.Paper.Words.essential_finite`](Paper/WordEssential.lean#L39)  

**Definitions and data**  
[`WilliamsSSE.Paper.Words.Proper`](Paper/TrimStep.lean#L17) · [`WilliamsSSE.Paper.Words.outer`](Paper/WordOuter.lean#L23) · [`WilliamsSSE.Paper.Words.reducedAt`](Paper/WordReduced.lean#L14) · [`WilliamsSSE.Paper.Words.essentialPairs`](Paper/WordEssential.lean#L22)  

<a id="claim-20-9"></a>

### Example 20.9 · A three-letter word with zero delay

[PDF p. 142](pdf/sse-decidability-identification.pdf#page=142) · [TeX line 10370](pdf/sse-decidability-identification.tex#L10370) · [Lean statements](Statements.lean#L2345) · **Direct**

The word is the actual list of the three displayed pairs with flattened entries. Its length is minimal among all nonnegative delays.

**Theorems**  
[`WilliamsSSE.Paper.Words.Four.pow_A`](Paper/FourProduct.lean#L16) · [`WilliamsSSE.Paper.Words.Four.step`](Paper/DelayFour.lean#L18) · [`WilliamsSSE.Paper.Words.Four.word_pair`](Paper/FourProduct.lean#L25) · [`WilliamsSSE.Paper.Words.Four.example_valid`](Paper/FourProduct.lean#L37) · [`WilliamsSSE.Paper.Words.Four.lower`](Paper/DelayFour.lean#L29)  
[`WilliamsSSE.Paper.Words.Four.minimal_length`](Paper/FourLeast.lean#L10) · [`WilliamsSSE.Paper.Words.Four.shortest`](Paper/FourLeast.lean#L22)  

**Definitions and data**  
[`WilliamsSSE.Paper.Words.Four.A₀`](Paper/DelayFour.lean#L13) · [`WilliamsSSE.Paper.Words.Four.B₀`](Paper/DelayFour.lean#L14) · [`WilliamsSSE.Paper.Words.Four.C₀`](Paper/DelayFour.lean#L15) · [`WilliamsSSE.Paper.Words.Four.R₀`](Paper/DelayFour.lean#L16) · [`WilliamsSSE.Paper.Words.Four.word`](Paper/FourProduct.lean#L12)  

<a id="claim-20-generators"></a>

### Section 20.7, generator search · Completion by pairs of opposite signs

[TeX line 10379](pdf/sse-decidability-identification.tex#L10379) · [Lean statements](Statements.lean#L2359) · **Direct**

Each pass omits previously tested pairs. The final finite set contains exactly the minimal nonzero nonnegative integral solutions. It is independent of the order of the rows and repetitions. The executable checks in GeneratorExamples.lean are separate from this universal proof.

**Theorems**  
[`WilliamsSSE.Paper.Generators.covers_iff`](Paper/GeneratorOrder.lean#L23) · [`WilliamsSSE.Paper.Generators.comparable`](Paper/GeneratorOrder.lean#L34) · [`WilliamsSSE.Paper.Generators.select`](Paper/GeneratorMinimal.lean#L17) · [`WilliamsSSE.Paper.Generators.once`](Paper/GeneratorHalt.lean#L14) · [`WilliamsSSE.Paper.Generators.halt`](Paper/GeneratorHalt.lean#L26)  
[`WilliamsSSE.Paper.Generators.complete_eq`](Paper/GeneratorLoop.lean#L48) · [`WilliamsSSE.Paper.Generators.Generates.close`](Paper/GeneratorBasis.lean#L53) · [`WilliamsSSE.Paper.Generators.replace_two`](Paper/GeneratorReplace.lean#L12) · [`WilliamsSSE.Paper.Generators.exact_sum`](Paper/GeneratorExact.lean#L12) · [`WilliamsSSE.Paper.Generators.Exact.between`](Paper/GeneratorExact.lean#L32)  
[`WilliamsSSE.Paper.Generators.one_row`](Paper/GeneratorRow.lean#L16) · [`WilliamsSSE.Paper.Generators.Generates.thin`](Paper/GeneratorThin.lean#L25) · [`WilliamsSSE.Paper.Generators.minimal`](Paper/GeneratorCertificate.lean#L46) · [`WilliamsSSE.Paper.Generators.all_solutions`](Paper/GeneratorCertificate.lean#L55) · [`WilliamsSSE.Paper.Generators.independent`](Paper/GeneratorCertificate.lean#L61)  

**Definitions and data**  
[`WilliamsSSE.Paper.Generators.smallest`](Paper/GeneratorMinimal.lean#L11) · [`WilliamsSSE.Paper.Generators.pass`](Paper/GeneratorPass.lean#L21) · [`WilliamsSSE.Paper.Generators.loop`](Paper/GeneratorLoop.lean#L12) · [`WilliamsSSE.Paper.Generators.generate`](Paper/GeneratorRows.lean#L33)  

<a id="section-21"></a>

## 21. Space for the unrestricted decision

<a id="claim-21-1"></a>

### Theorem 21.1 · Deterministic polynomial space on explicit binary matrix pairs

[PDF p. 144](pdf/sse-decidability-identification.pdf#page=144) · [TeX line 10432](pdf/sse-decidability-identification.tex#L10432) · [Lean statements](Statements.lean#L2380) · **Direct**

A single finite device and a polynomial precede the quantifiers over both matrices. The tape result starts on a binary input with blank work tapes. The path predicate bounds every head position through halt, and the final state accepts exactly the reflexive transitive closure of elementary rectangular factorizations. The executable parser and certificate validator run on the specified binary strings. They reject an impossible matrix order before reading its entries. A single bounded decision machine accepts exactly those inputs with at least one valid certificate. It rejects all inputs for which the parser returns none.

**Theorems**  
[`WilliamsSSE.Paper.Machine.unrestricted`](Paper/CheckUnrestricted.lean#L19) · [`WilliamsSSE.Paper.Machine.explicit_test`](Paper/CheckUnrestricted.lean#L31) · [`WilliamsSSE.Paper.Machine.Binary.polynomial_space`](Paper/BinaryDecision.lean#L22) · [`WilliamsSSE.Paper.Machine.Bit.input_length`](Paper/StackDecision.lean#L18) · [`WilliamsSSE.Paper.Machine.Bit.sse_machine`](Paper/StackDecision.lean#L34)  
[`WilliamsSSE.Paper.Machine.Bit.Explicit.sse`](Paper/ExplicitRun.lean#L32) · [`WilliamsSSE.Paper.Machine.Bit.Tapes.sse`](Paper/HeadDecision.lean#L27) · [`WilliamsSSE.Paper.Machine.Bit.Tapes.Language.encoded`](Paper/FormatDynamical.lean#L28) · [`WilliamsSSE.Paper.Machine.Bit.Tapes.Language.both_languages`](Paper/FormatDynamical.lean#L20) · [`WilliamsSSE.Paper.Machine.Bit.BinaryChecker.bits_eq`](Paper/BinaryCheckerPrint.lean#L29)  
[`WilliamsSSE.Paper.Machine.Bit.BinaryChecker.step_eq`](Paper/BinaryCheckerRead.lean#L30) · [`WilliamsSSE.Paper.Machine.Bit.BinaryChecker.scan_eq`](Paper/BinaryCheckerRead.lean#L41) · [`WilliamsSSE.Paper.Machine.Bit.BinaryChecker.field_limit`](Paper/BinaryCheckerMatrix.lean#L40) · [`WilliamsSSE.Paper.Machine.Bit.BinaryChecker.parse_code`](Paper/BinaryCheckerParse.lean#L23) · [`WilliamsSSE.Paper.Machine.Bit.BinaryChecker.parse_eq`](Paper/BinaryCheckerExact.lean#L11)  
[`WilliamsSSE.Paper.Machine.Bit.BinaryChecker.primitive`](Paper/BinaryCheckerExact.lean#L26) · [`WilliamsSSE.Paper.Machine.Bit.BinaryChecker.round_trip`](Paper/BinaryCheckerExact.lean#L28) · [`WilliamsSSE.Paper.Machine.Bit.BinaryChecker.rejects`](Paper/BinaryCheckerExact.lean#L32) · [`WilliamsSSE.Paper.Machine.Bit.BinaryChecker.check_iff`](Paper/BinaryCheckerProof.lean#L20) · [`WilliamsSSE.Paper.Machine.Bit.BinaryChecker.exists_iff`](Paper/BinaryCheckerProof.lean#L34)  
[`WilliamsSSE.Paper.Machine.Bit.BinaryChecker.conjugacy`](Paper/BinaryCheckerProof.lean#L45) · [`WilliamsSSE.Paper.Machine.Bit.BinaryChecker.check_primitive`](Paper/BinaryCheckerPrimitive.lean#L14) · [`WilliamsSSE.Paper.Machine.Bit.BinaryChecker.verified_language`](Paper/BinaryCheckerPrimitive.lean#L25)  

**Definitions and data**  
[`WilliamsSSE.Paper.Machine.Bit.BinaryChecker.pack`](Paper/BinaryCheckerPrint.lean#L15) · [`WilliamsSSE.Paper.Machine.Bit.BinaryChecker.bits`](Paper/BinaryCheckerPrint.lean#L18) · [`WilliamsSSE.Paper.Machine.Bit.BinaryChecker.step`](Paper/BinaryCheckerRead.lean#L11) · [`WilliamsSSE.Paper.Machine.Bit.BinaryChecker.scan`](Paper/BinaryCheckerRead.lean#L34) · [`WilliamsSSE.Paper.Machine.Bit.BinaryChecker.matrix`](Paper/BinaryCheckerMatrix.lean#L12)  
[`WilliamsSSE.Paper.Machine.Bit.BinaryChecker.parse`](Paper/BinaryCheckerParse.lean#L11) · [`WilliamsSSE.Paper.Machine.Bit.BinaryChecker.check`](Paper/BinaryCheckerProof.lean#L11)  

<a id="claim-21-timer"></a>

### Running-time remark · Running time and Note 181, Problem 4.1

[TeX line 10439](pdf/sse-decidability-identification.tex#L10439) · [Lean statements](Statements.lean#L2412) · **Direct**

The configuration count for a given input and a single right endmarker has N + 1 possible suffixes. It records all head positions and the four symbols in every bounded tape segment. Determinism excludes repetition. The numerical estimate includes the input copy and the local simulation.

**Theorems**  
[`WilliamsSSE.Paper.Machine.Bit.config_time`](Paper/StackConfigurations.lean#L55) · [`WilliamsSSE.Paper.Space.running_time`](Paper/Space.lean#L63) · [`WilliamsSSE.Paper.Space.polynomial_space_time`](Paper/Space.lean#L79) · [`WilliamsSSE.Paper.Machine.Bit.Track.time`](Paper/TapeTime.lean#L21) · [`WilliamsSSE.Paper.Machine.Bit.Track.expTime`](Paper/TapeTime.lean#L36)  
[`WilliamsSSE.Paper.Machine.Bit.Explicit.sse`](Paper/ExplicitRun.lean#L32) · [`WilliamsSSE.Paper.Machine.Bit.Tapes.sse`](Paper/HeadDecision.lean#L27) · [`WilliamsSSE.Paper.Machine.Bit.Tapes.Path.configurations`](Paper/HeadCardinal.lean#L13) · [`WilliamsSSE.Paper.Machine.Bit.Tapes.Path.exponential`](Paper/HeadCardinal.lean#L28) · [`WilliamsSSE.Paper.Machine.Bit.Explicit.tape_timing`](Paper/TapeTiming.lean#L12)  
[`WilliamsSSE.Paper.Machine.Bit.Tapes.Language.encoded`](Paper/FormatDynamical.lean#L28)  

**Definitions and data**  
[`WilliamsSSE.Paper.Machine.Bit.Explicit.exponent`](Paper/ExplicitPower.lean#L12)  

<a id="claim-21-relation"></a>

### Section 21.1 · Phase order before localization

[TeX line 10477](pdf/sse-decidability-identification.tex#L10477) · [Lean statements](Statements.lean#L2426) · **Combined**

The gcd condition is proved for every prescribed residue. Return lengths through the square of the order suffice to compute the periods, and the test needs no access to the common multiple beyond its divisibility and positivity hypotheses.

**Theorems**  
[`WilliamsSSE.Paper.PhaseOrder.Difference.gcd`](Paper/PhaseGap.lean#L11) · [`WilliamsSSE.Paper.PhaseOrder.padded`](Paper/PhaseGap.lean#L50) · [`WilliamsSSE.Paper.PhaseOrder.route_iff`](Paper/PhaseTest.lean#L17) · [`WilliamsSSE.Paper.PhaseOrder.phase_order`](Paper/PhaseTest.lean#L28) · [`WilliamsSSE.Paper.PhaseOrder.small_return`](Paper/PhasePeriod.lean#L11)  
[`WilliamsSSE.Paper.PhaseOrder.divides_all`](Paper/PhasePeriod.lean#L26) · [`WilliamsSSE.Paper.PhaseOrder.period_spec`](Paper/PhasePeriod.lean#L50) · [`WilliamsSSE.Paper.PhaseOrder.period_le`](Paper/PhaseShort.lean#L11) · [`WilliamsSSE.Paper.PhaseOrder.bound`](Paper/PhaseShort.lean#L18) · [`WilliamsSSE.Paper.PhaseOrder.short_test`](Paper/PhaseShort.lean#L23)  
[`WilliamsSSE.Paper.PhaseOrder.access_period`](Paper/PhaseFunction.lean#L16) · [`WilliamsSSE.Paper.PhaseOrder.access_gcd`](Paper/PhaseFunction.lean#L31) · [`WilliamsSSE.Paper.PhaseOrder.decision`](Paper/PhaseDecision.lean#L27) · [`WilliamsSSE.Paper.Clearing.Supports.principal`](Paper/ClearingUpsets.lean#L51) · [`WilliamsSSE.Paper.StableOrder.integral_models`](Paper/StableTable.lean#L17)  
[`WilliamsSSE.Paper.StableOrder.reduce_basis`](Paper/QuotientSized.lean#L31) · [`WilliamsSSE.Paper.StableOrder.image_table`](Paper/QuotientProduct.lean#L26) · [`WilliamsSSE.Paper.StableOrder.logicalBits_polynomial`](Paper/CostInput.lean#L144)  

<a id="claim-21-edge"></a>

### Equation (21.1) · Testing one localized edge and its inverse

[TeX line 10573](pdf/sse-decidability-identification.tex#L10573) · [Lean statements](Statements.lean#L2446) · **Direct**

The two elementary labels are U and V divided by the positive scale in the reverse direction. The test is integral, including the divisibility condition for the central element. Composition adds clearing exponents.

**Theorems**  
[`WilliamsSSE.Paper.Local.test_iff`](Paper/LocalTest.lean#L24) · [`WilliamsSSE.Paper.Local.Direct.iso`](Paper/LocalDirect.lean#L48) · [`WilliamsSSE.Paper.Local.reverse`](Paper/LocalInclusion.lean#L24) · [`WilliamsSSE.Paper.Local.directs_mem`](Paper/LocalTest.lean#L32) · [`WilliamsSSE.Paper.Local.links_mem`](Paper/LocalLinks.lean#L13)  
[`WilliamsSSE.Paper.Local.reversible`](Paper/LocalLinks.lean#L19) · [`WilliamsSSE.Paper.Local.Clears.comp`](Paper/LocalArrow.lean#L60) · [`WilliamsSSE.Paper.Local.Travel.iso`](Paper/LocalPath.lean#L20)  

**Definitions and data**  
[`WilliamsSSE.Paper.Local.Arrow`](Paper/LocalArrow.lean#L21) · [`WilliamsSSE.Paper.Local.Clears`](Paper/LocalArrow.lean#L54) · [`WilliamsSSE.Paper.Local.Iso`](Paper/LocalArrow.lean#L68) · [`WilliamsSSE.Paper.Local.Direct`](Paper/LocalDirect.lean#L26) · [`WilliamsSSE.Paper.Local.test`](Paper/LocalTest.lean#L13)  

<a id="claim-21-graph"></a>

### Section 21.2, size and paths · Uniform coordinate boxes and exact path products

[TeX line 10584](pdf/sse-decidability-identification.tex#L10584) · [Lean statements](Statements.lean#L2461) · **Combined**

The two descents bound single inclusions before basis changes are inserted. Arbitrary localized maps are exact path products. Evaluation at an idempotent identifies the corner loops. The finite images also account for the kernel in the nilpotent layers.

**Theorems**  
[`WilliamsSSE.Paper.Local.adjacent`](Paper/LocalEdge.lean#L39) · [`WilliamsSSE.Paper.Local.time_descent`](Paper/LocalRefine.lean#L68) · [`WilliamsSSE.Paper.Local.scalar_descent`](Paper/LocalRefine.lean#L44) · [`WilliamsSSE.Paper.Local.Control.change`](Paper/LocalUniform.lean#L65) · [`WilliamsSSE.Paper.Local.Control.compare`](Paper/LocalIntersection.lean#L39)  
[`WilliamsSSE.Paper.Local.localized`](Paper/LocalOrder.lean#L50) · [`WilliamsSSE.Paper.Local.isomorphism`](Paper/LocalSolver.lean#L21) · [`WilliamsSSE.Paper.Local.automorphisms`](Paper/LocalSolver.lean#L27) · [`WilliamsSSE.Paper.Local.total_bits`](Paper/LocalGraph.lean#L45) · [`WilliamsSSE.Paper.Local.totalBits_polynomial`](Paper/CostLocal.lean#L132)  
[`WilliamsSSE.Paper.OrderLocalization.evaluation`](Paper/OrderEvaluations.lean#L24) · [`WilliamsSSE.Paper.OrderLocalization.loops`](Paper/OrderGenerators.lean#L41) · [`WilliamsSSE.Paper.Corner.Layers.generate`](Paper/CornerDense.lean#L46) · [`WilliamsSSE.Paper.Corner.full_image`](Paper/CornerImages.lean#L33) · [`WilliamsSSE.Paper.Corner.Cover.power`](Paper/CornerProduct.lean#L60)  
[`WilliamsSSE.Paper.Corner.cap_le`](Paper/CornerCap.lean#L28) · [`WilliamsSSE.Paper.Corner.sample_bound`](Paper/CornerSamples.lean#L33) · [`WilliamsSSE.Paper.Corner.cap_bits`](Paper/CornerCap.lean#L46) · [`WilliamsSSE.Paper.Corner.all_images`](Paper/CornerJoint.lean#L33)  

**Definitions and data**  
[`WilliamsSSE.Paper.Local.first`](Paper/LocalUniform.lean#L26) · [`WilliamsSSE.Paper.Local.room`](Paper/LocalUniform.lean#L27) · [`WilliamsSSE.Paper.Local.span`](Paper/LocalUniform.lean#L28) · [`WilliamsSSE.Paper.Local.envelope`](Paper/LocalUniform.lean#L29) · [`WilliamsSSE.Paper.Local.width`](Paper/LocalUniform.lean#L30)  
[`WilliamsSSE.Paper.Local.total`](Paper/LocalUniform.lean#L31) · [`WilliamsSSE.Paper.Corner.ceiling`](Paper/CornerCap.lean#L16) · [`WilliamsSSE.Paper.Corner.cap`](Paper/CornerCap.lean#L17)  

<a id="claim-21-lift"></a>

### Section 21.3 · Clearing powers and lifting across a nilpotent ideal

[TeX line 10695](pdf/sse-decidability-identification.tex#L10695) · [Lean statements](Statements.lean#L2490) · **Combined**

The logarithmic kernel bound supplies a clearing exponent. The correction recursion gives a common exponent of twice the nilpotence index times that exponent. The complete time guarantee uses the compiled bounded-space decision.

**Theorems**  
[`WilliamsSSE.Paper.Corner.clears_by`](Paper/CornerDenominator.lean#L36) · [`WilliamsSSE.Paper.Corner.Reduction.lift_one`](Paper/CornerSection.lean#L28) · [`WilliamsSSE.Paper.Corner.correction_time`](Paper/CornerCorrect.lean#L43) · [`WilliamsSSE.Paper.Corner.Reduction.fixed_lift`](Paper/RegisterPrescribe.lean#L30) · [`WilliamsSSE.Paper.Corner.Reduction.lift`](Paper/CornerLift.lean#L23)  
[`WilliamsSSE.Paper.Corner.kernel_sample`](Paper/CornerSamples.lean#L51) · [`WilliamsSSE.Paper.Corner.Observation.time`](Paper/CornerObserve.lean#L23) · [`WilliamsSSE.Paper.StableOrder.Projection.cleared`](Paper/StableWatch.lean#L19) · [`WilliamsSSE.Paper.StableOrder.clear_all`](Paper/StableMeasure.lean#L16) · [`WilliamsSSE.Paper.Machine.Bit.sse_machine`](Paper/StackDecision.lean#L34)  

**Definitions and data**  
[`WilliamsSSE.Paper.Corner.correction`](Paper/CornerCorrect.lean#L11)  

<a id="claim-21-product"></a>

### Section 21.4 · Bit access to large integers, determinants and products

[TeX line 10738](pdf/sse-decidability-identification.tex#L10738) · [Lean statements](Statements.lean#L2503) · **Combined**

The bounded registers hold a column and a carry while requested bits are recomputed. Products use tables of logarithmic depth in the number of factors. The integer reciprocal estimate supplies one trial quotient with a single correction.

**Theorems**  
[`WilliamsSSE.Paper.Machine.carry_bound`](Paper/ReadableCarry.lean#L24) · [`WilliamsSSE.Paper.Machine.next_carry`](Paper/ReadableCarry.lean#L32) · [`WilliamsSSE.Paper.Machine.sum_digit`](Paper/ReadableCarry.lean#L38) · [`WilliamsSSE.Paper.Machine.Stream.sum`](Paper/ReadableSum.lean#L26) · [`WilliamsSSE.Paper.Machine.Read.complement`](Paper/ReadableCompare.lean#L26)  
[`WilliamsSSE.Paper.Machine.Read.lt`](Paper/ReadableCompare.lean#L51) · [`WilliamsSSE.Paper.Machine.Read.sub`](Paper/ReadableCompare.lean#L66) · [`WilliamsSSE.Paper.Machine.Read.mul`](Paper/ReadableMultiply.lean#L13) · [`WilliamsSSE.Paper.Space.Division.exact_product`](Paper/Division.lean#L20) · [`WilliamsSSE.Paper.Space.Division.error`](Paper/Division.lean#L31)  
[`WilliamsSSE.Paper.Space.Division.near`](Paper/Division.lean#L46) · [`WilliamsSSE.Paper.Space.Division.divide_eq`](Paper/Division.lean#L95) · [`WilliamsSSE.Paper.Space.Division.degree`](Paper/Division.lean#L101) · [`WilliamsSSE.Paper.Space.Division.width`](Paper/Division.lean#L108) · [`WilliamsSSE.Paper.Machine.Read.trial`](Paper/ReadableDivide.lean#L36)  
[`WilliamsSSE.Paper.Machine.Read.divide`](Paper/ReadableDivide.lean#L47) · [`WilliamsSSE.Paper.Machine.Read.mod`](Paper/ReadableDivide.lean#L63) · [`WilliamsSSE.Paper.Machine.Signed.mul`](Paper/ReadableInt.lean#L48) · [`WilliamsSSE.Paper.Machine.Signed.div`](Paper/ReadableQuotient.lean#L35) · [`WilliamsSSE.Paper.Machine.Stream.product`](Paper/ReadableProduct.lean#L13)  
[`WilliamsSSE.Paper.Machine.Matrices.product`](Paper/RegisterProduct.lean#L13) · [`WilliamsSSE.Paper.IntegralDet.determinant_eq`](Paper/DetAlgorithm.lean#L48) · [`WilliamsSSE.Paper.Machine.Entries.det`](Paper/RegisterDet.lean#L45) · [`WilliamsSSE.Paper.Machine.Entries.adj`](Paper/RegisterAdjugate.lean#L13)  

**Definitions and data**  
[`WilliamsSSE.Paper.Machine.Read`](Paper/ReadableDigits.lean#L45) · [`WilliamsSSE.Paper.Machine.column`](Paper/ReadableCarry.lean#L15) · [`WilliamsSSE.Paper.Machine.carry`](Paper/ReadableCarry.lean#L17)  

<a id="claim-21-search"></a>

### Section 21.4, graph search · Implicit graph, exact resources and path queries

[TeX line 10807](pdf/sse-decidability-identification.tex#L10807) · [Lean statements](Statements.lean#L2532) · **Combined**

The six-field record includes the control tag. The explicit search transition count treats adjacency as one call. The final machine charges for the edge tests and reads individual entries of the forward and reversed path numerators.

**Theorems**  
[`WilliamsSSE.Paper.Address.addr_tuple`](Paper/AddressUnique.lean#L35) · [`WilliamsSSE.Paper.Address.tuple_addr`](Paper/AddressBox.lean#L43) · [`WilliamsSSE.Paper.Address.code_matrix`](Paper/AddressUnique.lean#L38) · [`WilliamsSSE.Paper.Address.matrix_code`](Paper/AddressBox.lean#L40) · [`WilliamsSSE.Paper.Address.graph_reduce`](Paper/AddressClock.lean#L46)  
[`WilliamsSSE.Paper.Address.partial_sum`](Paper/AddressScratch.lean#L14) · [`WilliamsSSE.Paper.Address.clock_size`](Paper/AddressScratch.lean#L40) · [`WilliamsSSE.Paper.Address.congruence_size`](Paper/AddressScratch.lean#L47) · [`WilliamsSSE.Paper.Address.recognizes`](Paper/AddressResources.lean#L19) · [`WilliamsSSE.Paper.Search.midpoint_iff`](Paper/Midpoint.lean#L55)  
[`WilliamsSSE.Paper.Search.bounded_iff`](Paper/Midpoint.lean#L76) · [`WilliamsSSE.Paper.Search.reachable_iff`](Paper/Midpoint.lean#L82) · [`WilliamsSSE.Paper.Search.predecessor_iff`](Paper/Midpoint.lean#L90) · [`WilliamsSSE.Paper.Search.shortest_decrease`](Paper/Midpoint.lean#L103) · [`WilliamsSSE.Paper.Search.storage_injective`](Paper/Packing.lean#L119)  
[`WilliamsSSE.Paper.Search.space`](Paper/Stack.lean#L163) · [`WilliamsSSE.Paper.Search.exact_resources`](Paper/SearchTime.lean#L42) · [`WilliamsSSE.Paper.Search.exponential`](Paper/SearchTime.lean#L52) · [`WilliamsSSE.Paper.Address.resources`](Paper/AddressResources.lean#L27) · [`WilliamsSSE.Paper.Machine.Edges.follow`](Paper/RegisterWalker.lean#L23)  
[`WilliamsSSE.Paper.Machine.Edges.position`](Paper/RegisterWalker.lean#L34) · [`WilliamsSSE.Paper.Machine.GraphData.steps`](Paper/RegisterWalkRead.lean#L30) · [`WilliamsSSE.Paper.Machine.GraphData.numerators`](Paper/RegisterWalkRead.lean#L35)  

<a id="claim-21-sign"></a>

### Section 21.5 · Common-sign detection and the size of the comparison factor

[TeX line 10863](pdf/sse-decidability-identification.tex#L10863) · [Lean statements](Statements.lean#L2557) · **Direct**

The bounded power detects the sign on a nonempty matched pair. In the common-period case the row and column estimates use short overlaps and give the stated factor without using a large powered entry as the comparison factor.

**Theorems**  
[`WilliamsSSE.Paper.RatioSign.cancellation`](Paper/RatioSignLoss.lean#L44) · [`WilliamsSSE.Paper.RatioSign.losses`](Paper/RatioSignLoss.lean#L67) · [`WilliamsSSE.Paper.RatioSign.half`](Paper/RatioSignGeometric.lean#L17) · [`WilliamsSSE.Paper.RatioSign.geometric`](Paper/RatioSignGeometric.lean#L32) · [`WilliamsSSE.Paper.RatioSign.positive`](Paper/RatioSignDelay.lean#L11)  
[`WilliamsSSE.Paper.RatioSign.criterion`](Paper/RatioSignDelay.lean#L45) · [`WilliamsSSE.Paper.RatioSign.overlap`](Paper/RatioSignShort.lean#L37) · [`WilliamsSSE.Paper.RatioSign.row`](Paper/RatioSignColumn.lean#L32) · [`WilliamsSSE.Paper.RatioSign.column`](Paper/RatioSignColumn.lean#L15) · [`WilliamsSSE.Paper.RatioSign.balance`](Paper/RatioSignCell.lean#L14)  
[`WilliamsSSE.Paper.Machine.signDelay`](Paper/CheckInput.lean#L40) · [`WilliamsSSE.Paper.Machine.signs_test`](Paper/CheckSign.lean#L20)  

**Definitions and data**  
[`WilliamsSSE.Paper.RatioSign.Balanced`](Paper/RatioSignLoss.lean#L11) · [`WilliamsSSE.Paper.RatioSign.ratio`](Paper/RatioSignColumn.lean#L11) · [`WilliamsSSE.Paper.RatioSign.delay`](Paper/RatioSignCell.lean#L29)  

<a id="claim-21-basis"></a>

### Section 21.6 · A triangular basis from independently selected minors

[TeX line 10937](pdf/sse-decidability-identification.tex#L10937) · [Lean statements](Statements.lean#L2574) · **Combined**

One scalar block supplies the distinguished minor for every row prefix. The formal recipe computes the gcd and the needed column combinations from that prefix, including the empty prefix. Determinantal divisibility gives both inclusions of lattices.

**Theorems**  
[`WilliamsSSE.Paper.Stairs.enlarged_iff`](Paper/Stairs.lean#L43) · [`WilliamsSSE.Paper.Stairs.intermediate`](Paper/Stairs.lean#L57) · [`WilliamsSSE.Paper.Minors.scalar_minor`](Paper/Diagonal.lean#L20) · [`WilliamsSSE.Paper.Minors.prefix_data`](Paper/Diagonal.lean#L40) · [`WilliamsSSE.Paper.Minors.powers`](Paper/Diagonal.lean#L58)  
[`WilliamsSSE.Paper.MinorWeights.exponent_eq`](Paper/Capped.lean#L51) · [`WilliamsSSE.Paper.MinorWeights.selected`](Paper/Capped.lean#L80) · [`WilliamsSSE.Paper.MinorWeights.double`](Paper/Newton.lean#L41) · [`WilliamsSSE.Paper.MinorWeights.precision`](Paper/Newton.lean#L51) · [`WilliamsSSE.Paper.MinorWeights.correct`](Paper/Remainders.lean#L40)  
[`WilliamsSSE.Paper.MinorWeights.sparse`](Paper/Sparse.lean#L34) · [`WilliamsSSE.Paper.Minors.effect`](Paper/Cofactors.lean#L37) · [`WilliamsSSE.Paper.Minors.exact_division`](Paper/Cofactors.lean#L30) · [`WilliamsSSE.Paper.Minors.criterion`](Paper/Minors.lean#L69) · [`WilliamsSSE.Paper.Minors.on_diagonal`](Paper/Triangular.lean#L44)  
[`WilliamsSSE.Paper.Minors.determinant`](Paper/Triangular.lean#L62) · [`WilliamsSSE.Paper.Minors.triangular_basis`](Paper/Triangular.lean#L67) · [`WilliamsSSE.Paper.Minors.build`](Paper/Diagonal.lean#L74) · [`WilliamsSSE.Paper.Machine.Signed.newton`](Paper/RegisterNewton.lean#L13) · [`WilliamsSSE.Paper.Machine.Entries.gcd`](Paper/RegisterPrefixes.lean#L29)  
[`WilliamsSSE.Paper.Machine.Entries.candidates`](Paper/RegisterCofactor.lean#L30) · [`WilliamsSSE.Paper.Machine.Entries.triangular`](Paper/RegisterTriangular.lean#L15) · [`WilliamsSSE.Paper.Machine.basis_value`](Paper/RegisterBasis.lean#L40) · [`WilliamsSSE.Paper.Minors.basis_index`](Paper/MinorIndex.lean#L15) · [`WilliamsSSE.Paper.Minors.rows_gcd`](Paper/MinorIndex.lean#L33)  
[`WilliamsSSE.Paper.Minors.prefix_index`](Paper/MinorIndex.lean#L43)  

**Definitions and data**  
[`WilliamsSSE.Paper.Minors.HasScalar`](Paper/Diagonal.lean#L15)  

<a id="claim-21-finish"></a>

### Section 21.7 · Reading the signed comparison and evaluating the periodic character

[TeX line 11007](pdf/sse-decidability-identification.tex#L11007) · [Lean statements](Statements.lean#L2603) · **Combined**

The signed comparison word is queried one step at a time. The machine uses the finite-difference period, half-edge records, a test for membership in the periodic subgroup and the comparison with prescribed forward map. The primitive case feeds the recurrent test and then the unrestricted reduction.

**Theorems**  
[`WilliamsSSE.Paper.Machine.ladder_frame`](Paper/RegisterChain.lean#L16) · [`WilliamsSSE.Paper.Machine.ladder_word`](Paper/RegisterChain.lean#L26) · [`WilliamsSSE.Paper.Machine.Entries.rectangles`](Paper/RegisterRectangles.lean#L13) · [`WilliamsSSE.Paper.Counting.modulus`](Paper/PeriodMod.lean#L41) · [`WilliamsSSE.Paper.Counting.width`](Paper/PeriodMod.lean#L51)  
[`WilliamsSSE.Paper.Counting.nonnegative`](Paper/PeriodMod.lean#L60) · [`WilliamsSSE.Paper.Counting.evaluation`](Paper/Counters.lean#L65) · [`WilliamsSSE.Paper.Counting.counter_size`](Paper/Counters.lean#L82) · [`WilliamsSSE.Paper.Machine.Journey.pick_regular`](Paper/JourneyRegular.lean#L20) · [`WilliamsSSE.Paper.Machine.Journey.specified`](Paper/JourneyPrimitive.lean#L23)  
[`WilliamsSSE.Paper.Machine.Journey.total_cost`](Paper/JourneyRead.lean#L31) · [`WilliamsSSE.Paper.Machine.Journey.price`](Paper/JourneyPrice.lean#L20) · [`WilliamsSSE.Paper.Machine.group_test`](Paper/CountSpan.lean#L42) · [`WilliamsSSE.Paper.Machine.Journey.primitive`](Paper/JourneyPrimitive.lean#L40) · [`WilliamsSSE.Paper.Machine.Journey.prescribed`](Paper/JourneyPrimitive.lean#L56)  
[`WilliamsSSE.Paper.Machine.recurrent_test`](Paper/CheckRecurrent.lean#L17) · [`WilliamsSSE.Paper.Machine.unrestricted`](Paper/CheckUnrestricted.lean#L19)  

<a id="claim-21-encoding"></a>

### Section 21.8, input · Field lengths, parsing and injectivity

[TeX line 11089](pdf/sse-decidability-identification.tex#L11089) · [Lean statements](Statements.lean#L2622) · **Direct**

A field groups its length code and its digits. The input includes a leading length field in the low digits and a terminal one at the high end. The standard tape reads high end first so the first field becomes accessible at the top of the first stack.

**Theorems**  
[`WilliamsSSE.Paper.Machine.Binary.head_push`](Paper/BinaryPrefix.lean#L35) · [`WilliamsSSE.Paper.Machine.Binary.tail_push`](Paper/BinaryPrefix.lean#L38) · [`WilliamsSSE.Paper.Machine.Binary.push_bounds`](Paper/BinaryPrefix.lean#L45) · [`WilliamsSSE.Paper.Machine.Binary.stream_length`](Paper/BinaryMatrix.lean#L31) · [`WilliamsSSE.Paper.Machine.Binary.write_injective`](Paper/BinaryInput.lean#L38)  
[`WilliamsSSE.Paper.Machine.Binary.bounds`](Paper/BinaryInput.lean#L20) · [`WilliamsSSE.Paper.Machine.Binary.injective`](Paper/BinaryInput.lean#L52) · [`WilliamsSSE.Paper.Machine.Binary.data`](Paper/BinaryDecision.lean#L15) · [`WilliamsSSE.Paper.Machine.Bit.input_length`](Paper/StackDecision.lean#L18) · [`WilliamsSSE.Paper.Machine.Bit.Tapes.stream_word`](Paper/HeadInput.lean#L20)  
[`WilliamsSSE.Paper.Machine.Bit.Tapes.stream_injective`](Paper/HeadInput.lean#L36)  

**Definitions and data**  
[`WilliamsSSE.Paper.ShortLag.digits`](Paper/LagLength.lean#L10) · [`WilliamsSSE.Paper.ShortLag.size`](Paper/LagLength.lean#L12) · [`WilliamsSSE.Paper.Machine.Binary.push`](Paper/BinaryPrefix.lean#L17) · [`WilliamsSSE.Paper.Machine.Binary.stream`](Paper/BinaryMatrix.lean#L15) · [`WilliamsSSE.Paper.Machine.Binary.encode`](Paper/BinarySeries.lean#L15)  
[`WilliamsSSE.Paper.Machine.Binary.write`](Paper/BinaryMatrix.lean#L19) · [`WilliamsSSE.Paper.Machine.Binary.size`](Paper/BinaryInput.lean#L17) · [`WilliamsSSE.Paper.Machine.Binary.code`](Paper/BinaryInput.lean#L18) · [`WilliamsSSE.Paper.Machine.Binary.input`](Paper/BinaryInput.lean#L59)  

<a id="claim-21-program"></a>

### Section 21.8, program and witnesses · Fixed program, bounded terms and checking candidate strings

[TeX line 11105](pdf/sse-decidability-identification.tex#L11105) · [Lean statements](Statements.lean#L2644) · **Combined**

Closed programs have bounded table depth and register usage. The clipped evaluator agrees on intended data. The compression result bounds the number of generators and their exponents. Checking algebraic conditions after decoding gives soundness for arbitrary strings.

**Theorems**  
[`WilliamsSSE.Paper.Machine.Term.clipped_le`](Paper/RegisterCapped.lean#L41) · [`WilliamsSSE.Paper.Machine.Run.agrees`](Paper/RegisterAgrees.lean#L27) · [`WilliamsSSE.Paper.Comparisons.card_states`](Paper/ComparisonStates.lean#L41) · [`WilliamsSSE.Paper.Comparison.reorder`](Paper/ComparisonAction.lean#L37) · [`WilliamsSSE.Paper.Comparison.commute`](Paper/ComparisonAction.lean#L46)  
[`WilliamsSSE.Paper.Comparison.determined`](Paper/ComparisonRange.lean#L27) · [`WilliamsSSE.Paper.Comparison.range_size`](Paper/ComparisonRange.lean#L39) · [`WilliamsSSE.Paper.Comparison.selection`](Paper/ComparisonSelect.lean#L14) · [`WilliamsSSE.Paper.Comparison.collect`](Paper/ComparisonSelect.lean#L33) · [`WilliamsSSE.Paper.Comparison.compress`](Paper/ComparisonPack.lean#L21)  
[`WilliamsSSE.Paper.Machine.bothWays`](Paper/DeliveryTwo.lean#L31) · [`WilliamsSSE.Paper.Machine.deliver`](Paper/DeliveryFiltered.lean#L38) · [`WilliamsSSE.Paper.Machine.starts`](Paper/CheckInitial.lean#L30) · [`WilliamsSSE.Paper.Machine.discharge`](Paper/CheckDischarge.lean#L20) · [`WilliamsSSE.Paper.Machine.recurrent_test`](Paper/CheckRecurrent.lean#L17)  

**Definitions and data**  
[`WilliamsSSE.Paper.Machine.Term`](Paper/RegisterCode.lean#L30) · [`WilliamsSSE.Paper.Machine.Op.apply`](Paper/RegisterCode.lean#L19) · [`WilliamsSSE.Paper.Machine.Run`](Paper/RegisterCode.lean#L41) · [`WilliamsSSE.Paper.Machine.Term.eval`](Paper/RegisterExecution.lean#L46) · [`WilliamsSSE.Paper.Machine.Term.clipped`](Paper/RegisterCapped.lean#L26)  

<a id="claim-21-interpreter"></a>

### Section 21.8, interpreter · Simulation of bounded recursion with binary stacks

[TeX line 11181](pdf/sse-decidability-identification.tex#L11181) · [Lean statements](Statements.lean#L2666) · **Direct**

The polynomial in the register exponent bounds pending fields. The compiler gives a finite instruction table. `k` in the Lean type indexes a bank of `k + 1` stacks so that stack zero is always available.

**Theorems**  
[`WilliamsSSE.Paper.Machine.Bit.execution`](Paper/StackSimulation.lean#L16) · [`WilliamsSSE.Paper.Machine.Bit.closed`](Paper/StackSimulation.lean#L64) · [`WilliamsSSE.Paper.Machine.Bit.live_bounds`](Paper/StackBits.lean#L43) · [`WilliamsSSE.Paper.Machine.Bit.interpreter`](Paper/StackNext.lean#L40) · [`WilliamsSSE.Paper.Machine.Bit.min_times`](Paper/TapeCap.lean#L12)  
[`WilliamsSSE.Paper.Machine.Bit.Work.copy`](Paper/TapeReserve.lean#L40) · [`WilliamsSSE.Paper.Machine.Bit.Work.inc`](Paper/TapeArithmetic.lean#L21) · [`WilliamsSSE.Paper.Machine.Bit.Work.dec`](Paper/TapeArithmetic.lean#L24) · [`WilliamsSSE.Paper.Machine.Bit.Easy.fold`](Paper/TapeFold.lean#L17) · [`WilliamsSSE.Paper.Machine.Bit.Easy.mul`](Paper/TapeProduct.lean#L22)  
[`WilliamsSSE.Paper.Machine.Bit.Easy.power`](Paper/TapeProduct.lean#L27) · [`WilliamsSSE.Paper.Machine.Bit.Easy.div`](Paper/TapeBoundary.lean#L29) · [`WilliamsSSE.Paper.Machine.Bit.Easy.sqrt`](Paper/TapeBoundary.lean#L45) · [`WilliamsSSE.Paper.Machine.Bit.Easy.pair`](Paper/TapeTuple.lean#L14) · [`WilliamsSSE.Paper.Machine.Bit.Easy.left`](Paper/TapeTuple.lean#L17)  
[`WilliamsSSE.Paper.Machine.Bit.Easy.right`](Paper/TapeTuple.lean#L25) · [`WilliamsSSE.Paper.Machine.Bit.Easy.head`](Paper/TapeFields.lean#L44) · [`WilliamsSSE.Paper.Machine.Bit.Easy.tail`](Paper/TapeFields.lean#L47) · [`WilliamsSSE.Paper.Machine.Bit.Easy.push`](Paper/TapeLog.lean#L37) · [`WilliamsSSE.Paper.Machine.Bit.implement`](Paper/StackPolynomial.lean#L27)  
[`WilliamsSSE.Paper.Machine.Bit.Exec.simulate`](Paper/TapeCompiled.lean#L32) · [`WilliamsSSE.Paper.Machine.Bit.Work.compute`](Paper/TapeOutput.lean#L37) · [`WilliamsSSE.Paper.Machine.Bit.Track.time`](Paper/TapeTime.lean#L21)  

**Definitions and data**  
[`WilliamsSSE.Paper.Machine.Bit.cost`](Paper/StackScope.lean#L40)  

<a id="claim-21-time"></a>

### Section 21.8, all inputs · A strict all-length numerical time bound

[TeX line 11243](pdf/sse-decidability-identification.tex#L11243) · [Lean statements](Statements.lean#L2692) · **Direct**

Both estimates concern the same finite device. For the bounded set of short inputs a fixed table evaluates a time-limited simulation at construction time. The size of the device is not a running cost.

**Theorems**  
[`WilliamsSSE.Paper.Machine.Bit.Explicit.geometric`](Paper/ExplicitPower.lean#L24) · [`WilliamsSSE.Paper.Machine.Bit.Explicit.majorant`](Paper/ExplicitPower.lean#L34) · [`WilliamsSSE.Paper.Machine.Bit.Explicit.lower`](Paper/ExplicitPower.lean#L43) · [`WilliamsSSE.Paper.Machine.Bit.Explicit.Read.bounds`](Paper/ExplicitRead.lean#L35) · [`WilliamsSSE.Paper.Machine.Bit.Explicit.Read.size`](Paper/ExplicitReadSize.lean#L27)  
[`WilliamsSSE.Paper.Machine.Bit.Explicit.restore_path`](Paper/ExplicitReturn.lean#L20) · [`WilliamsSSE.Paper.Machine.Bit.Explicit.cached`](Paper/ExplicitShort.lean#L32) · [`WilliamsSSE.Paper.Machine.Bit.Explicit.scan_budget`](Paper/ExplicitBudget.lean#L15) · [`WilliamsSSE.Paper.Machine.Bit.Explicit.started`](Paper/ExplicitLarge.lean#L13) · [`WilliamsSSE.Paper.Machine.Bit.Explicit.full_budget`](Paper/ExplicitBudget.lean#L30)  
[`WilliamsSSE.Paper.Machine.Bit.Explicit.timing`](Paper/ExplicitRun.lean#L13) · [`WilliamsSSE.Paper.Machine.Bit.Explicit.sse`](Paper/ExplicitRun.lean#L32) · [`WilliamsSSE.Paper.Machine.Bit.Explicit.exponent_linear`](Paper/TapeNumeric.lean#L12) · [`WilliamsSSE.Paper.Machine.Bit.Explicit.short_tape`](Paper/TapeNumeric.lean#L18) · [`WilliamsSSE.Paper.Machine.Bit.Explicit.long_tape`](Paper/TapeNumeric.lean#L28)  
[`WilliamsSSE.Paper.Machine.Bit.Explicit.tape_timing`](Paper/TapeTiming.lean#L12) · [`WilliamsSSE.Paper.Machine.Bit.Tapes.Language.encoded`](Paper/FormatDynamical.lean#L28)  

**Definitions and data**  
[`WilliamsSSE.Paper.Machine.Bit.Explicit.exponent`](Paper/ExplicitPower.lean#L12) · [`WilliamsSSE.Paper.Machine.Bit.Explicit.polynomial`](Paper/ExplicitPower.lean#L14) · [`WilliamsSSE.Paper.Machine.Bit.Explicit.threshold`](Paper/ExplicitPower.lean#L17) · [`WilliamsSSE.Paper.Machine.Bit.Explicit.table`](Paper/ExplicitTable.lean#L42) · [`WilliamsSSE.Paper.Machine.Bit.Explicit.prepare`](Paper/ExplicitLarge.lean#L27)  

<a id="claim-21-tape"></a>

### Section 21.8, local machine · Local four-symbol work tapes

[TeX line 11295](pdf/sse-decidability-identification.tex#L11295) · [Lean statements](Statements.lean#L2716) · **Direct**

The transition reads the current control, one input symbol or endmarker and the tuple of scanned symbols. It edits at most one work tape. The exact cost is twice the sum of the input length, the original step count and one. The additional cell on each tape is its origin. A stack gains at most one digit per instruction. The final first tape carries all output digits in order, with the marked bottom interpreted as one.

**Theorems**  
[`WilliamsSSE.Paper.Machine.Bit.Tapes.enc_clear`](Paper/HeadEncode.lean#L26) · [`WilliamsSSE.Paper.Machine.Bit.Tapes.enc_pop`](Paper/HeadEncode.lean#L39) · [`WilliamsSSE.Paper.Machine.Bit.Tapes.pos_le`](Paper/HeadSpace.lean#L34) · [`WilliamsSSE.Paper.Machine.Bit.Tapes.test_tag`](Paper/HeadVisible.lean#L46) · [`WilliamsSSE.Paper.Machine.Bit.Tapes.pop_works`](Paper/HeadEdits.lean#L36)  
[`WilliamsSSE.Paper.Machine.Bit.Tapes.push_works`](Paper/HeadPush.lean#L14) · [`WilliamsSSE.Paper.Machine.Bit.Tapes.advance_all`](Paper/HeadPath.lean#L23) · [`WilliamsSSE.Paper.Machine.Bit.Tapes.copy_stream`](Paper/HeadLoad.lean#L34) · [`WilliamsSSE.Paper.Machine.Bit.Tapes.simulation`](Paper/HeadStart.lean#L29) · [`WilliamsSSE.Paper.Machine.Bit.Tapes.overhead`](Paper/HeadDecision.lean#L20)  
[`WilliamsSSE.Paper.Machine.Bit.Tapes.sse`](Paper/HeadDecision.lean#L27) · [`WilliamsSSE.Paper.Machine.Bit.Tapes.Region.advance`](Paper/HeadRegion.lean#L37) · [`WilliamsSSE.Paper.Machine.Bit.Tapes.same_suffix`](Paper/HeadRegion.lean#L47) · [`WilliamsSSE.Paper.Machine.Bit.Tapes.record_injective`](Paper/HeadRecord.lean#L29) · [`WilliamsSSE.Paper.Machine.Bit.Tapes.records`](Paper/HeadRecord.lean#L44)  
[`WilliamsSSE.Paper.Machine.Bit.Tapes.Path.frames`](Paper/HeadTrace.lean#L10) · [`WilliamsSSE.Paper.Machine.Bit.Tapes.Path.endpoint`](Paper/HeadTrace.lean#L28) · [`WilliamsSSE.Paper.Machine.Bit.Tapes.Path.configurations`](Paper/HeadCardinal.lean#L13) · [`WilliamsSSE.Paper.Machine.Bit.Tapes.Path.exponential`](Paper/HeadCardinal.lean#L28) · [`WilliamsSSE.Paper.Machine.Bit.Explicit.exponent_linear`](Paper/TapeNumeric.lean#L12)  
[`WilliamsSSE.Paper.Machine.Bit.Explicit.short_tape`](Paper/TapeNumeric.lean#L18) · [`WilliamsSSE.Paper.Machine.Bit.Explicit.long_tape`](Paper/TapeNumeric.lean#L28) · [`WilliamsSSE.Paper.Machine.Bit.Explicit.tape_timing`](Paper/TapeTiming.lean#L12) · [`WilliamsSSE.Paper.Machine.Bit.Tapes.Language.encoded`](Paper/FormatDynamical.lean#L28) · [`WilliamsSSE.Paper.Machine.Bit.Tapes.step_height`](Paper/HeadGrowth.lean#L11)  
[`WilliamsSSE.Paper.Machine.Bit.Tapes.track_height`](Paper/HeadGrowth.lean#L49) · [`WilliamsSSE.Paper.Machine.Bit.Tapes.input_height`](Paper/HeadGrowth.lean#L59) · [`WilliamsSSE.Paper.Machine.Bit.Tapes.Tape.read_add`](Paper/HeadReadback.lean#L15) · [`WilliamsSSE.Paper.Machine.Bit.Tapes.encoded_contents`](Paper/HeadReadback.lean#L26) · [`WilliamsSSE.Paper.Machine.Bit.Tapes.output_digits`](Paper/HeadReadback.lean#L35)  
[`WilliamsSSE.Paper.Machine.Bit.Tapes.exact_run`](Paper/HeadReadback.lean#L39) · [`WilliamsSSE.Paper.Machine.Bit.Tapes.positive_path`](Paper/HeadOutput.lean#L13) · [`WilliamsSSE.Paper.Machine.Bit.Tapes.output_run`](Paper/HeadOutput.lean#L19)  

**Definitions and data**  
[`WilliamsSSE.Paper.Machine.Bit.Tapes.Program`](Paper/HeadLocal.lean#L31) · [`WilliamsSSE.Paper.Machine.Bit.Tapes.Program.step`](Paper/HeadLocal.lean#L39) · [`WilliamsSSE.Paper.Machine.Bit.Tapes.Path`](Paper/HeadLocal.lean#L47) · [`WilliamsSSE.Paper.Machine.Bit.Tapes.compile`](Paper/HeadControl.lean#L30) · [`WilliamsSSE.Paper.Machine.Bit.Tapes.Unwritten`](Paper/HeadRegion.lean#L10)  
[`WilliamsSSE.Paper.Machine.Bit.Tapes.Region`](Paper/HeadRegion.lean#L13) · [`WilliamsSSE.Paper.Machine.Bit.Tapes.Record`](Paper/HeadRecord.lean#L10) · [`WilliamsSSE.Paper.Machine.Bit.Tapes.record`](Paper/HeadRecord.lean#L13) · [`WilliamsSSE.Paper.Machine.Bit.Tapes.Tape.contents`](Paper/HeadReadback.lean#L12)  

<a id="claim-21-format"></a>

### Section 21.8, arbitrary binary inputs · Total decision on arbitrary binary strings

[TeX line 11374](pdf/sse-decidability-identification.tex#L11374) · [Lean statements](Statements.lean#L2760) · **Direct**

A fixed machine starts on an arbitrary finite Boolean string and blank work tapes. Acceptance requires the canonical encoding of an actual pair linked by a strong equivalence. Empty strings, leading zeros and all other malformed fields are rejected. Both descriptions of the language have the same time and space bounds. The decoder is primitive recursive on ordinary lists of bits. It returns a unique pair of canonical row-major records exactly on the encoder image. The primitive recursive Boolean agrees with the fixed tape machine on every string.

**Theorems**  
[`WilliamsSSE.Paper.Machine.Binary.Format.Prefix.rebuild`](Paper/FormatSeries.lean#L35) · [`WilliamsSSE.Paper.Machine.Binary.Format.MatrixOK.rebuild`](Paper/FormatMatrix.lean#L24) · [`WilliamsSSE.Paper.Machine.Binary.Format.pair_code`](Paper/FormatPair.lean#L17) · [`WilliamsSSE.Paper.Machine.Binary.Format.Valid.rebuild`](Paper/FormatPair.lean#L26) · [`WilliamsSSE.Paper.Machine.Binary.Format.format_iff`](Paper/FormatPair.lean#L35)  
[`WilliamsSSE.Paper.Machine.Binary.Format.positive_iff`](Paper/FormatPair.lean#L40) · [`WilliamsSSE.Paper.Machine.Binary.Format.format_test`](Paper/FormatTest.lean#L33) · [`WilliamsSSE.Paper.Machine.Binary.Format.language`](Paper/FormatSpace.lean#L16) · [`WilliamsSSE.Paper.Machine.Binary.Format.total_machine`](Paper/FormatSpace.lean#L43) · [`WilliamsSSE.Paper.Machine.Bit.Tapes.Language.from_bits`](Paper/FormatBits.lean#L42)  
[`WilliamsSSE.Paper.Machine.Bit.Tapes.Language.numerical`](Paper/FormatStack.lean#L13) · [`WilliamsSSE.Paper.Machine.Bit.Tapes.Language.all_strings`](Paper/FormatTotal.lean#L30) · [`WilliamsSSE.Paper.Machine.Bit.Tapes.Language.both_languages`](Paper/FormatDynamical.lean#L20) · [`WilliamsSSE.Paper.Machine.Binary.Format.counter_bits`](Paper/FormatCounters.lean#L40) · [`WilliamsSSE.Paper.Machine.Bit.Tapes.Language.encoded`](Paper/FormatDynamical.lean#L28)  
[`WilliamsSSE.Paper.Machine.Bit.Tapes.Language.dynamical_iff`](Paper/FormatDynamical.lean#L17) · [`WilliamsSSE.Paper.Machine.Bit.BoundedRun.valuation`](Paper/BoundedFields.lean#L13) · [`WilliamsSSE.Paper.Machine.Bit.BoundedRun.width_primitive`](Paper/BoundedFields.lean#L29) · [`WilliamsSSE.Paper.Machine.Bit.BoundedRun.drop_primitive`](Paper/BoundedFields.lean#L41) · [`WilliamsSSE.Paper.Machine.Bit.BoundedRun.decode_record`](Paper/BoundedRecords.lean#L15)  
[`WilliamsSSE.Paper.Machine.Bit.BoundedRun.read_code`](Paper/BoundedDecoder.lean#L28) · [`WilliamsSSE.Paper.Machine.Bit.BoundedRun.canonical_primitive`](Paper/BoundedDecoder.lean#L38) · [`WilliamsSSE.Paper.Machine.Bit.BoundedRun.Canonical.rebuild`](Paper/BoundedDecoder.lean#L47) · [`WilliamsSSE.Paper.Machine.Bit.BoundedRun.unpack_primitive`](Paper/BoundedParse.lean#L18) · [`WilliamsSSE.Paper.Machine.Bit.BoundedRun.unpack_iff`](Paper/BoundedParse.lean#L25)  
[`WilliamsSSE.Paper.Machine.Bit.BoundedRun.unique`](Paper/BoundedParse.lean#L40) · [`WilliamsSSE.Paper.Machine.Bit.BoundedRun.accept_primitive`](Paper/BoundedLanguage.lean#L20) · [`WilliamsSSE.Paper.Machine.Bit.BoundedRun.language_primitive`](Paper/BoundedLanguage.lean#L35) · [`WilliamsSSE.Paper.Machine.Bit.BoundedRun.shifts_primitive`](Paper/BoundedLanguage.lean#L38) · [`WilliamsSSE.Paper.Machine.Bit.BoundedRun.accept_code`](Paper/BoundedLanguage.lean#L41)  
[`WilliamsSSE.Paper.Machine.Bit.BoundedRun.agreement`](Paper/BoundedAgreement.lean#L14)  

**Definitions and data**  
[`WilliamsSSE.Paper.Machine.Bit.Tapes.Language.Yes`](Paper/FormatBits.lean#L14) · [`WilliamsSSE.Paper.Machine.Bit.Tapes.Language.Bounded`](Paper/FormatTotal.lean#L13) · [`WilliamsSSE.Paper.Machine.Bit.Tapes.Language.Dynamical`](Paper/FormatDynamical.lean#L14) · [`WilliamsSSE.Paper.Machine.Bit.BoundedRun.record`](Paper/BoundedRecords.lean#L13) · [`WilliamsSSE.Paper.Machine.Bit.BoundedRun.records`](Paper/BoundedRecords.lean#L49)  
[`WilliamsSSE.Paper.Machine.Bit.BoundedRun.readPair`](Paper/BoundedDecoder.lean#L24) · [`WilliamsSSE.Paper.Machine.Bit.BoundedRun.Canonical`](Paper/BoundedDecoder.lean#L35) · [`WilliamsSSE.Paper.Machine.Bit.BoundedRun.unpack`](Paper/BoundedParse.lean#L15) · [`WilliamsSSE.Paper.Machine.Bit.BoundedRun.accept`](Paper/BoundedLanguage.lean#L17)  

<a id="claim-21-2"></a>

### Theorem 21.2 · One exponential bound for both kinds of lag witness

[PDF p. 157](pdf/sse-decidability-identification.pdf#page=157) · [TeX line 11423](pdf/sse-decidability-identification.tex#L11423) · [Lean statements](Statements.lean#L2802) · **Direct**

The lag is positive. For a strong equivalence the forward product is permitted an additional nonnegative power of the target, with no assertion about the length of its realizing word. The input length controls the sum of the two field sizes.

**Theorems**  
[`WilliamsSSE.Paper.ShortLag.trim`](Paper/LagCore.lean#L31) · [`WilliamsSSE.Paper.ShortLag.certificates`](Paper/LagExplicit.lean#L10) · [`WilliamsSSE.Paper.ShortLag.recurrent`](Paper/LagMatching.lean#L30) · [`WilliamsSSE.Paper.ShortLag.Core.bound`](Paper/LagCore.lean#L23) · [`WilliamsSSE.Paper.ShortLag.shorten`](Paper/LagBounded.lean#L16)  
[`WilliamsSSE.Paper.ShortLag.uniform`](Paper/LagReturn.lean#L24) · [`WilliamsSSE.Paper.ShortLag.bits_polynomial`](Paper/CostLag.lean#L25) · [`WilliamsSSE.Paper.ShortLag.polynomial_cost`](Paper/CostLag.lean#L31) · [`WilliamsSSE.Paper.ShortLag.short_lag`](Paper/LagPolynomial.lean#L22) · [`WilliamsSSE.Paper.ShortLag.shift`](Paper/LagTests.lean#L20)  
[`WilliamsSSE.Paper.ShortLag.strong`](Paper/LagTests.lean#L29) · [`WilliamsSSE.Paper.ShortLag.single`](Paper/LagTests.lean#L33) · [`WilliamsSSE.Paper.Machine.Bit.input_length`](Paper/StackDecision.lean#L18)  

**Definitions and data**  
[`WilliamsSSE.Paper.ShortLag.digits`](Paper/LagLength.lean#L10) · [`WilliamsSSE.Paper.ShortLag.size`](Paper/LagLength.lean#L12) · [`WilliamsSSE.Paper.ShortLag.Witness`](Paper/LagLength.lean#L36) · [`WilliamsSSE.Paper.ShortLag.Both`](Paper/LagExplicit.lean#L21) · [`WilliamsSSE.Paper.ShortLag.bits`](Paper/LagBounded.lean#L14)  
[`WilliamsSSE.Paper.ShortLag.limitAt`](Paper/LagTests.lean#L13)  

<a id="claim-21-corner"></a>

### Section 21.9, the order · Stable projection, order and quotient sizes

[TeX line 11447](pdf/sse-decidability-identification.tex#L11447) · [Lean statements](Statements.lean#L2823) · **Combined**

The projected order records an integral representative at a uniform time. The minor estimate supplies a bounded generalized inverse. Kernel and fibre estimates give small integral bases, a quotient basis and lifts. The central clock acts by one common-period step on the observed summand.

**Theorems**  
[`WilliamsSSE.Paper.ShortLag.saturation`](Paper/LagReturn.lean#L37) · [`WilliamsSSE.Paper.ShortLag.matching`](Paper/LagMatching.lean#L14) · [`WilliamsSSE.Paper.StableOrder.projection`](Paper/StableProjection.lean#L16) · [`WilliamsSSE.Paper.StableOrder.Projection.central`](Paper/StableProjection.lean#L28) · [`WilliamsSSE.Paper.StableOrder.Projection.fixed`](Paper/StableProjection.lean#L23)  
[`WilliamsSSE.Paper.StableOrder.Projection.cleared`](Paper/StableWatch.lean#L19) · [`WilliamsSSE.Paper.StableOrder.Projection.clock_power`](Paper/StableCross.lean#L11) · [`WilliamsSSE.Paper.Pivot.sharp_minor`](Paper/MinorSharp.lean#L29) · [`WilliamsSSE.Paper.Pivot.small_inverse`](Paper/SmallInverse.lean#L22) · [`WilliamsSSE.Paper.StableOrder.Projection.step_inverse`](Paper/StableScalar.lean#L27)  
[`WilliamsSSE.Paper.StableOrder.Projection.integral_inverse`](Paper/StableLiftTime.lean#L20) · [`WilliamsSSE.Paper.StableOrder.Projection.denominator`](Paper/StableScalar.lean#L40) · [`WilliamsSSE.Paper.Elimination.kernel`](Paper/ElimKernel.lean#L16) · [`WilliamsSSE.Paper.Elimination.solve`](Paper/ElimSimultaneous.lean#L16) · [`WilliamsSSE.Paper.StableOrder.sized_basis`](Paper/StableSized.lean#L31)  
[`WilliamsSSE.Paper.StableOrder.trace_bound`](Paper/QuotientCoord.lean#L25) · [`WilliamsSSE.Paper.StableOrder.reduce_basis`](Paper/QuotientSized.lean#L31) · [`WilliamsSSE.Paper.StableOrder.project_clock`](Paper/QuotientClock.lean#L15) · [`WilliamsSSE.Paper.StableOrder.project_data`](Paper/QuotientClock.lean#L24) · [`WilliamsSSE.Paper.StableOrder.Projection.polynomial`](Paper/StableRestrict.lean#L35)  
[`WilliamsSSE.Paper.StableOrder.Projection.polynomial_inverse`](Paper/StableInversePolynomial.lean#L16) · [`WilliamsSSE.Paper.StableOrder.RangeAt.inverse_right`](Paper/StableInversePolynomial.lean#L11) · [`WilliamsSSE.Paper.StableOrder.Projection.power_formulas`](Paper/StablePowerPolynomial.lean#L14)  

**Definitions and data**  
[`WilliamsSSE.Paper.StableOrder.adjoin`](Paper/StableAdjoin.lean#L17)  

<a id="claim-21-3"></a>

### Lemma 21.3 · Uniform positivity after a bounded delay

[PDF p. 159](pdf/sse-decidability-identification.pdf#page=159) · [TeX line 11546](pdf/sse-decidability-identification.tex#L11546) · [Lean statements](Statements.lean#L2849) · **Direct**

The zero sign vector means positive multipliers. Their homomorphisms descend across the radical. Clearing denominators and applying the orbit bound yields one delay for all factors of the indicated size, including both directions. From the filtered representation and its positive reference the proof constructs the phase signs. It gives one bit bound for forward and inverse blocks, at both the source loops and the maps to the target, and all finite combinations with nonnegative real coefficients. The bit bound is polynomial in polynomially bounded data.

**Theorems**  
[`WilliamsSSE.Paper.PhaseColor.Character.mul`](Paper/PhaseCharacter.lean#L14) · [`WilliamsSSE.Paper.PhaseColor.Character.nil`](Paper/PhaseCharacter.lean#L19) · [`WilliamsSSE.Paper.PhaseColor.Character.descend`](Paper/PhaseDescend.lean#L15) · [`WilliamsSSE.Paper.PhaseColor.Source.character`](Paper/PhaseSource.lean#L28) · [`WilliamsSSE.Paper.PhaseColor.Source.detects`](Paper/PhaseSource.lean#L44)  
[`WilliamsSSE.Paper.PhaseColor.Detects.complete`](Paper/PhaseSigns.lean#L15) · [`WilliamsSSE.Paper.PhaseColor.by_reference`](Paper/PhaseLoop.lean#L32) · [`WilliamsSSE.Paper.Corner.Observation.delay`](Paper/CornerObserve.lean#L39) · [`WilliamsSSE.Paper.Corner.Observation.piece`](Paper/CornerObserve.lean#L44) · [`WilliamsSSE.Paper.Corner.Observation.compose`](Paper/CornerWait.lean#L19)  
[`WilliamsSSE.Paper.Corner.Rounded.delay`](Paper/CornerWait.lean#L39) · [`WilliamsSSE.Paper.Rounding.convex`](Paper/RoundDelay.lean#L12) · [`WilliamsSSE.Paper.Orbit.stop_bits`](Paper/OrbitPolynomial.lean#L42) · [`WilliamsSSE.Paper.Corner.Observation.real_combinations`](Paper/CornerRealDelay.lean#L30) · [`WilliamsSSE.Paper.PhaseColor.visible`](Paper/PhaseFromBlocks.lean#L34)  
[`WilliamsSSE.Paper.PhaseColor.split_time`](Paper/PhaseSourceRows.lean#L21) · [`WilliamsSSE.Paper.PhaseColor.read_rows`](Paper/PhaseSourceRows.lean#L26) · [`WilliamsSSE.Paper.PhaseColor.all_combinations`](Paper/PhaseSimultaneous.lean#L30) · [`WilliamsSSE.Paper.PhaseColor.delay_size`](Paper/PhaseSimultaneous.lean#L40) · [`WilliamsSSE.Paper.PhaseColor.delay_polynomial`](Paper/PhaseBounded.lean#L21)  
[`WilliamsSSE.Paper.PhaseColor.real_bound`](Paper/PhaseBounded.lean#L29)  

**Definitions and data**  
[`WilliamsSSE.Paper.Orbit.stop`](Paper/OrbitSynthesis.lean#L52) · [`WilliamsSSE.Paper.PhaseColor.PositiveRows`](Paper/PhaseSourceRows.lean#L16) · [`WilliamsSSE.Paper.PhaseColor.Uniform`](Paper/PhaseSimultaneous.lean#L21) · [`WilliamsSSE.Paper.PhaseColor.delayBits`](Paper/PhaseSimultaneous.lean#L38)  

<a id="claim-21-4"></a>

### Lemma 21.4 · Preserving a point while factoring a signed map

[PDF p. 159](pdf/sse-decidability-identification.pdf#page=159) · [TeX line 11594](pdf/sse-decidability-identification.tex#L11594) · [Lean statements](Statements.lean#L2876) · **Direct**

The sign corrections telescope, and the remaining error is in the nilpotent corner. The vertex bound uses the cardinality of the set on which the units act. A positive factorization has a number of source loops followed by one terminal factor. Given the path representing the signed map, a fixing unit and its inverse lie in the integral corner. Both product equalities are expanded on a finite list and one terminal factor. A separate polynomial bit bound applies to both convex representations by actual loop factors. The initial denominator is inferred from localization.

**Theorems**  
[`WilliamsSSE.Paper.Frames.project_kernel`](Paper/FrameKernel.lean#L49) · [`WilliamsSSE.Paper.Frames.solutions`](Paper/FrameEquations.lean#L43) · [`WilliamsSSE.Paper.Frames.Through.positive`](Paper/FramePositive.lean#L31) · [`WilliamsSSE.Paper.Corner.positive_pieces`](Paper/CornerPositive.lean#L19) · [`WilliamsSSE.Paper.Corner.lift_pieces`](Paper/CornerLiftAll.lean#L17)  
[`WilliamsSSE.Paper.Corner.path_lift`](Paper/CornerChain.lean#L19) · [`WilliamsSSE.Paper.Corner.gap_eq`](Paper/CornerFraction.lean#L30) · [`WilliamsSSE.Paper.Corner.fixing_power`](Paper/CornerStabilizer.lean#L30) · [`WilliamsSSE.Paper.Corner.adjust_point`](Paper/CornerStabilizer.lean#L41) · [`WilliamsSSE.Paper.Corner.twist_residual`](Paper/CornerTwist.lean#L32)  
[`WilliamsSSE.Paper.Corner.inverse_tail`](Paper/CornerSeries.lean#L20) · [`WilliamsSSE.Paper.Corner.Rounded.tail_bound`](Paper/CornerSeries.lean#L46) · [`WilliamsSSE.Paper.Corner.close_at`](Paper/CornerAtClose.lean#L16) · [`WilliamsSSE.Paper.Corner.precision_bits`](Paper/CornerPrecision.lean#L21) · [`WilliamsSSE.Paper.Corner.Blend.finite`](Paper/CornerMixture.lean#L38)  
[`WilliamsSSE.Paper.Corner.close_integral`](Paper/CornerExactFix.lean#L15) · [`WilliamsSSE.Paper.Corner.integral_fix`](Paper/CornerExactFix.lean#L34) · [`WilliamsSSE.Paper.Corner.Box.atom`](Paper/CornerAtomic.lean#L20) · [`WilliamsSSE.Paper.Corner.atom_bits`](Paper/CornerAtomSize.lean#L28) · [`WilliamsSSE.Paper.Corner.Rounded.atoms`](Paper/CornerAtomic.lean#L45)  
[`WilliamsSSE.Paper.Corner.small_factors`](Paper/CornerSmallFactors.lean#L19) · [`WilliamsSSE.Paper.Corner.Pieces.list`](Paper/CornerExplicitList.lean#L13) · [`WilliamsSSE.Paper.Corner.Pair.clears`](Paper/CornerExplicitList.lean#L35) · [`WilliamsSSE.Paper.Corner.Mixture.loops`](Paper/CornerExplicitBlend.lean#L21) · [`WilliamsSSE.Paper.Corner.in_integral_corner`](Paper/CornerExplicitBlend.lean#L31)  
[`WilliamsSSE.Paper.Corner.piece_cost`](Paper/CornerExplicitBits.lean#L20) · [`WilliamsSSE.Paper.Corner.summand_cost`](Paper/CornerExplicitBits.lean#L27) · [`WilliamsSSE.Paper.Corner.count_bits`](Paper/CornerExplicitBits.lean#L35) · [`WilliamsSSE.Paper.Corner.preserve_point`](Paper/CornerPreservePoint.lean#L23)  

**Definitions and data**  
[`WilliamsSSE.Paper.Corner.fixing`](Paper/CornerStabilizer.lean#L16) · [`WilliamsSSE.Paper.Corner.Mixture`](Paper/CornerMixture.lean#L14) · [`WilliamsSSE.Paper.Corner.ConvexLoops`](Paper/CornerExplicitBlend.lean#L15) · [`WilliamsSSE.Paper.Corner.InCorner`](Paper/CornerExplicitBlend.lean#L28) · [`WilliamsSSE.Paper.Corner.pieceBits`](Paper/CornerExplicitBits.lean#L14)  
[`WilliamsSSE.Paper.Corner.summandBits`](Paper/CornerExplicitBits.lean#L17)  

<a id="claim-21-action"></a>

### Section 21.9, finite action · Finite actions preserving realizability up to delay

[TeX line 11717](pdf/sse-decidability-identification.tex#L11717) · [Lean statements](Statements.lean#L2913) · **Combined**

A continuation state tests realization after delay. Transport of states is by the opposite multiplication convention for permutations. The point stabilizer retains the comparison and its sign. Deleting and restoring transient vertices adds the two deletion lags.

**Theorems**  
[`WilliamsSSE.Linear.compare`](Solutions/Sol_WilliamsSSE_direct.lean#L24643) · [`WilliamsSSE.Linear.image_delay`](Solutions/Sol_WilliamsSSE_direct.lean#L24703) · [`WilliamsSSE.Linear.inject_profiles`](Solutions/Sol_WilliamsSSE_direct.lean#L24792) · [`WilliamsSSE.Paper.Comparisons.card_states`](Paper/ComparisonStates.lean#L41) · [`WilliamsSSE.Paper.Comparisons.stateBits_polynomial`](Paper/CostLocal.lean#L99)  
[`WilliamsSSE.Paper.Corner.continuation`](Paper/CornerContinue.lean#L22) · [`WilliamsSSE.Paper.Corner.with_sign`](Paper/CornerActionSign.lean#L38) · [`WilliamsSSE.Paper.Corner.preserve_state`](Paper/CornerKeep.lean#L24) · [`WilliamsSSE.Paper.Corner.bounded_state`](Paper/CornerStablePoint.lean#L22) · [`WilliamsSSE.Paper.Corner.witness_state`](Paper/CornerAtPoint.lean#L22)  
[`WilliamsSSE.Paper.Corner.small_delay`](Paper/CornerSmallDelay.lean#L27) · [`WilliamsSSE.Paper.Corner.short_at`](Paper/CornerAtShort.lean#L21) · [`WilliamsSSE.Paper.Corner.lag_at`](Paper/CornerAtLag.lean#L24) · [`WilliamsSSE.Paper.Corner.short_lag`](Paper/CornerLag.lean#L28) · [`WilliamsSSE.Paper.StableOrder.choose_comparison`](Paper/StableChoose.lean#L22)  
[`WilliamsSSE.Paper.ShortLag.outward`](Paper/LagTravel.lean#L16) · [`WilliamsSSE.Paper.ShortLag.home`](Paper/LagTravel.lean#L23) · [`WilliamsSSE.Paper.ShortLag.shorten`](Paper/LagBounded.lean#L16)  

**Definitions and data**  
[`WilliamsSSE.Linear.state`](Solutions/Sol_WilliamsSSE_direct.lean#L24630) · [`WilliamsSSE.Linear.image`](Solutions/Sol_WilliamsSSE_direct.lean#L24691) · [`WilliamsSSE.Paper.Corner.Loop`](Paper/CornerGroup.lean#L48)  

<a id="claim-21-numeric"></a>

### Section 21.9, a monomial bound · The explicit degree and coefficient in the lag bound

[TeX line 11824](pdf/sse-decidability-identification.tex#L11824) · [Lean statements](Statements.lean#L2936) · **Direct**

The coefficient in the exponent is at most 2^64 and its degree is 34. For a raw digit count u the bound uses (u + 1)^34. The actual encoded tape length N absorbs the increment. This bounds a shift-equivalence lag for both assertions of Theorem 21.2.

**Theorems**  
[`WilliamsSSE.Paper.ShortLag.Majorant.plus`](Paper/LagEnvelope.lean#L24) · [`WilliamsSSE.Paper.ShortLag.Majorant.times`](Paper/LagEnvelope.lean#L31) · [`WilliamsSSE.Paper.ShortLag.Majorant.predecessor`](Paper/LagEnvelope.lean#L36) · [`WilliamsSSE.Paper.ShortLag.Majorant.shortLag_polynomial`](Paper/LagEnvelopeTotal.lean#L95) · [`WilliamsSSE.Paper.ShortLag.coefficient_bound`](Paper/LagNumerical.lean#L8)  
[`WilliamsSSE.Paper.ShortLag.Numerics.rowE_value`](Paper/LagWorksheet.lean#L271) · [`WilliamsSSE.Paper.ShortLag.Numerics.covers`](Paper/LagWorksheet.lean#L275) · [`WilliamsSSE.Paper.ShortLag.numerical_bound`](Paper/LagNumerical.lean#L12) · [`WilliamsSSE.Paper.ShortLag.numerical`](Paper/LagNumerical.lean#L18) · [`WilliamsSSE.Paper.ShortLag.binary_bound`](Paper/LagBinary.lean#L10)  
[`WilliamsSSE.Paper.ShortLag.binary_lag`](Paper/LagBinary.lean#L18) · [`WilliamsSSE.Paper.ShortLag.Numerics.Entry.number`](Paper/LagDisplay.lean#L13) · [`WilliamsSSE.Paper.ShortLag.Numerics.Entry.sum`](Paper/LagDisplay.lean#L16) · [`WilliamsSSE.Paper.ShortLag.Numerics.Entry.product`](Paper/LagDisplay.lean#L20) · [`WilliamsSSE.Paper.ShortLag.Numerics.Entry.raise`](Paper/LagDisplay.lean#L24)  
[`WilliamsSSE.Paper.ShortLag.Numerics.checkx`](Paper/LagDisplay.lean#L30)  

**Definitions and data**  
[`WilliamsSSE.Paper.ShortLag.Majorant.Upper`](Paper/LagEnvelope.lean#L13) · [`WilliamsSSE.Paper.ShortLag.Numerics.Entry.Bounds`](Paper/LagDisplay.lean#L8)  

<a id="claim-21-numorder"></a>

### Section 21.9, order · Order, basis and projection

[TeX line 11853](pdf/sse-decidability-identification.tex#L11853) · [Lean statements](Statements.lean#L2956) · **Direct**

The formulas for power, inverse and solution costs reduce the first block of inequalities to polynomial identities in the raw input size. The values of j, B, p, a and b control the minor, basis, projection, multiplication table and endpoints.

**Theorems**  
[`WilliamsSSE.Paper.ShortLag.Numerics.Charges.inverse_cost`](Paper/LagAccounting.lean#L16) · [`WilliamsSSE.Paper.ShortLag.Numerics.Charges.solution_cost`](Paper/LagAccounting.lean#L20) · [`WilliamsSSE.Paper.ShortLag.Numerics.Charges.coefficient`](Paper/LagAccounting.lean#L24) · [`WilliamsSSE.Paper.ShortLag.Numerics.Charges.trimmed`](Paper/LagAccounting.lean#L29) · [`WilliamsSSE.Paper.ShortLag.Numerics.Charges.minor`](Paper/LagAccounting.lean#L33)  
[`WilliamsSSE.Paper.ShortLag.Numerics.Charges.projection`](Paper/LagAccounting.lean#L37) · [`WilliamsSSE.Paper.ShortLag.Numerics.Charges.basis`](Paper/LagAccounting.lean#L42) · [`WilliamsSSE.Paper.ShortLag.Numerics.Charges.table`](Paper/LagAccounting.lean#L47) · [`WilliamsSSE.Paper.ShortLag.Numerics.Charges.endpoints`](Paper/LagAccounting.lean#L51) · [`WilliamsSSE.Paper.ShortLag.Numerics.checks`](Paper/LagDisplay.lean#L35)  
[`WilliamsSSE.Paper.ShortLag.Numerics.checkj`](Paper/LagDisplay.lean#L41) · [`WilliamsSSE.Paper.ShortLag.Numerics.checkB`](Paper/LagDisplay.lean#L50) · [`WilliamsSSE.Paper.ShortLag.Numerics.checka`](Paper/LagDisplay.lean#L59) · [`WilliamsSSE.Paper.ShortLag.Numerics.checkp`](Paper/LagDisplay.lean#L67) · [`WilliamsSSE.Paper.ShortLag.Numerics.checkb`](Paper/LagDisplay.lean#L77)  
[`WilliamsSSE.Paper.ShortLag.Numerics.bound_stableOrder_minorBits`](Paper/LagDisplayOrder.lean#L67) · [`WilliamsSSE.Paper.ShortLag.Numerics.bound_stableOrder_basisBits`](Paper/LagDisplayOrder.lean#L187) · [`WilliamsSSE.Paper.ShortLag.Numerics.bound_stableOrder_tableBits`](Paper/LagDisplayOrder.lean#L255) · [`WilliamsSSE.Paper.ShortLag.Numerics.bound_stableOrder_projectionBits`](Paper/LagDisplayOrder.lean#L363) · [`WilliamsSSE.Paper.ShortLag.Numerics.bound_stableOrder_readBits`](Paper/LagDisplayQuotient.lean#L76)  

<a id="claim-21-numquotient"></a>

### Section 21.9, quotient · Trace forms and quotient coordinates

[TeX line 11891](pdf/sse-decidability-identification.tex#L11891) · [Lean statements](Statements.lean#L2978) · **Direct**

The trace sensor, quotient section and integral kernel control the table and the images of the endpoints after passage to the quotient. The period and comparison estimates give the additional recording cost.

**Theorems**  
[`WilliamsSSE.Paper.ShortLag.Numerics.Charges.kernel`](Paper/LagAccounting.lean#L55) · [`WilliamsSSE.Paper.ShortLag.Numerics.Charges.section_cost`](Paper/LagAccounting.lean#L59) · [`WilliamsSSE.Paper.ShortLag.Numerics.Charges.quotient_table`](Paper/LagAccounting.lean#L64) · [`WilliamsSSE.Paper.ShortLag.Numerics.Charges.quotient_endpoints`](Paper/LagAccounting.lean#L69) · [`WilliamsSSE.Paper.ShortLag.Numerics.checkr`](Paper/LagDisplay.lean#L85)  
[`WilliamsSSE.Paper.ShortLag.Numerics.checkv`](Paper/LagDisplay.lean#L91) · [`WilliamsSSE.Paper.ShortLag.Numerics.checkl`](Paper/LagDisplay.lean#L98) · [`WilliamsSSE.Paper.ShortLag.Numerics.checkm`](Paper/LagDisplay.lean#L106) · [`WilliamsSSE.Paper.ShortLag.Numerics.checkc`](Paper/LagDisplay.lean#L114) · [`WilliamsSSE.Paper.ShortLag.Numerics.checkd`](Paper/LagDisplay.lean#L122)  
[`WilliamsSSE.Paper.ShortLag.Numerics.checki`](Paper/LagDisplay.lean#L130) · [`WilliamsSSE.Paper.ShortLag.Numerics.checkK`](Paper/LagDisplay.lean#L137) · [`WilliamsSSE.Paper.ShortLag.Numerics.bound_stableOrder_sensorBits`](Paper/LagDisplayQuotient.lean#L107) · [`WilliamsSSE.Paper.ShortLag.Numerics.bound_stableOrder_coverBits`](Paper/LagDisplayQuotient.lean#L261) · [`WilliamsSSE.Paper.ShortLag.Numerics.bound_stableOrder_qTableBits`](Paper/LagDisplayQuotient.lean#L342)  
[`WilliamsSSE.Paper.ShortLag.Numerics.bound_stableOrder_imageBits_2`](Paper/LagDisplayQuotient.lean#L375) · [`WilliamsSSE.Paper.ShortLag.Numerics.bound_comparisons_length`](Paper/LagDisplayGraph.lean#L14) · [`WilliamsSSE.Paper.ShortLag.Numerics.bound_sG_cutoffAt`](Paper/LagDisplayGraph.lean#L27) · [`WilliamsSSE.Paper.ShortLag.Numerics.bound_comparisons_degree`](Paper/LagDisplayGraph.lean#L41) · [`WilliamsSSE.Paper.ShortLag.Numerics.bound_comparisons_stateBits`](Paper/LagDisplayGraph.lean#L54)  

<a id="claim-21-numlattice"></a>

### Section 21.9, lattice · Bounds in the integral graph

[TeX line 11917](pdf/sse-decidability-identification.tex#L11917) · [Lean statements](Statements.lean#L3000) · **Direct**

A transition is estimated at two argument sizes. The resulting allowance covers both the growing lattice description and the denominators.

**Theorems**  
[`WilliamsSSE.Paper.ShortLag.Numerics.Charges.cap_cost`](Paper/LagCostPath.lean#L11) · [`WilliamsSSE.Paper.ShortLag.Numerics.Charges.step_cost`](Paper/LagCostPath.lean#L15) · [`WilliamsSSE.Paper.ShortLag.Numerics.Charges.room_cost`](Paper/LagCostPath.lean#L26) · [`WilliamsSSE.Paper.ShortLag.Numerics.Charges.limit`](Paper/LagCostPath.lean#L30) · [`WilliamsSSE.Paper.ShortLag.Numerics.Charges.radius`](Paper/LagCostPath.lean#L35)  
[`WilliamsSSE.Paper.ShortLag.Numerics.Charges.box_cost`](Paper/LagCostPath.lean#L39) · [`WilliamsSSE.Paper.ShortLag.Numerics.Charges.graph`](Paper/LagCostPath.lean#L43) · [`WilliamsSSE.Paper.ShortLag.Numerics.checkL`](Paper/LagDisplay.lean#L144) · [`WilliamsSSE.Paper.ShortLag.Numerics.checkw`](Paper/LagDisplay.lean#L153) · [`WilliamsSSE.Paper.ShortLag.Numerics.checkW`](Paper/LagDisplay.lean#L164)  
[`WilliamsSSE.Paper.ShortLag.Numerics.checkg`](Paper/LagDisplay.lean#L177) · [`WilliamsSSE.Paper.ShortLag.Numerics.checkZ`](Paper/LagDisplay.lean#L187) · [`WilliamsSSE.Paper.ShortLag.Numerics.bound_corner_roomBits`](Paper/LagDisplayGraph.lean#L91) · [`WilliamsSSE.Paper.ShortLag.Numerics.bound_forms_limitBits`](Paper/LagDisplayGraph.lean#L197) · [`WilliamsSSE.Paper.ShortLag.Numerics.bound_local_transitionBits`](Paper/LagDisplayGraph.lean#L276)  
[`WilliamsSSE.Paper.ShortLag.Numerics.bound_local_roomBits`](Paper/LagDisplayGraph.lean#L283) · [`WilliamsSSE.Paper.ShortLag.Numerics.bound_local_envelopeBits`](Paper/LagDisplayGraph.lean#L339) · [`WilliamsSSE.Paper.ShortLag.Numerics.bound_local_transitionBits_2`](Paper/LagDisplayGraph.lean#L417) · [`WilliamsSSE.Paper.ShortLag.Numerics.bound_local_totalBits`](Paper/LagDisplayGraph.lean#L429) · [`WilliamsSSE.Paper.ShortLag.Numerics.bound_corner_graphBits`](Paper/LagDisplayGraph.lean#L444)  
[`WilliamsSSE.Paper.ShortLag.Numerics.bound_corner_allowance`](Paper/LagDisplayGraph.lean#L458)  

<a id="claim-21-numframes"></a>

### Section 21.9, frames · Lifts, path data and approximation

[TeX line 11946](pdf/sse-decidability-identification.tex#L11946) · [Lean statements](Statements.lean#L3023) · **Direct**

The cost of the two frame changes enters the correction in the nilpotent ideal. The majorant replaces a predecessor in the inverse series by its argument. The path data and approximation precision are then bounded separately.

**Theorems**  
[`WilliamsSSE.Paper.ShortLag.Numerics.Charges.kernel_size`](Paper/LagCostPath.lean#L53) · [`WilliamsSSE.Paper.ShortLag.Numerics.Charges.budget`](Paper/LagCostPath.lean#L57) · [`WilliamsSSE.Paper.ShortLag.Numerics.Charges.frame`](Paper/LagCostPath.lean#L62) · [`WilliamsSSE.Paper.ShortLag.Numerics.Charges.lift`](Paper/LagCostPath.lean#L70) · [`WilliamsSSE.Paper.ShortLag.Numerics.Charges.precision`](Paper/LagCostPath.lean#L78)  
[`WilliamsSSE.Paper.ShortLag.Numerics.checkD`](Paper/LagDisplay.lean#L194) · [`WilliamsSSE.Paper.ShortLag.Numerics.checkf`](Paper/LagDisplay.lean#L203) · [`WilliamsSSE.Paper.ShortLag.Numerics.checkh`](Paper/LagDisplay.lean#L212) · [`WilliamsSSE.Paper.ShortLag.Numerics.checkq`](Paper/LagDisplay.lean#L226) · [`WilliamsSSE.Paper.ShortLag.Numerics.checky`](Paper/LagDisplay.lean#L238)  
[`WilliamsSSE.Paper.ShortLag.Numerics.checkt`](Paper/LagDisplay.lean#L245) · [`WilliamsSSE.Paper.ShortLag.Numerics.checkT`](Paper/LagDisplay.lean#L252) · [`WilliamsSSE.Paper.ShortLag.Numerics.checkz`](Paper/LagDisplay.lean#L261) · [`WilliamsSSE.Paper.ShortLag.Numerics.bound_frames_kernelBits`](Paper/LagDisplayFrames.lean#L37) · [`WilliamsSSE.Paper.ShortLag.Numerics.bound_frames_budget`](Paper/LagDisplayFrames.lean#L97)  
[`WilliamsSSE.Paper.ShortLag.Numerics.bound_corner_frameBits`](Paper/LagDisplayFrames.lean#L225) · [`WilliamsSSE.Paper.ShortLag.Numerics.bound_corner_projectBits`](Paper/LagDisplayFrames.lean#L288) · [`WilliamsSSE.Paper.ShortLag.Numerics.bound_corner_layerBits`](Paper/LagDisplayFrames.lean#L340) · [`WilliamsSSE.Paper.ShortLag.Numerics.bound_corner_seriesBits`](Paper/LagDisplayFrames.lean#L360) · [`WilliamsSSE.Paper.ShortLag.Numerics.bound_corner_liftBits`](Paper/LagDisplayFrames.lean#L377)  
[`WilliamsSSE.Paper.ShortLag.Numerics.bound_forms_tupleBits`](Paper/LagDisplayPath.lean#L28) · [`WilliamsSSE.Paper.ShortLag.Numerics.bound_corner_pathBits`](Paper/LagDisplayPath.lean#L44) · [`WilliamsSSE.Paper.ShortLag.Numerics.bound_corner_precisionBits`](Paper/LagDisplayPath.lean#L129)  

<a id="claim-21-numparameters"></a>

### Section 21.9, parameters · Dependence on the remaining input width

[TeX line 11989](pdf/sse-decidability-identification.tex#L11989) · [Lean statements](Statements.lean#L3048) · **Direct**

For a fixed size of the initial matrices the phase parameter depends affinely on the remaining width. The identities for the records, spectrum and scalar data give its constant and linear coefficients.

**Theorems**  
[`WilliamsSSE.Paper.ShortLag.Numerics.Charges.record_cost`](Paper/LagCostOrbit.lean#L19) · [`WilliamsSSE.Paper.ShortLag.Numerics.Charges.spectrum_cost`](Paper/LagCostOrbit.lean#L23) · [`WilliamsSSE.Paper.ShortLag.Numerics.Charges.data_cost`](Paper/LagCostOrbit.lean#L27) · [`WilliamsSSE.Paper.ShortLag.Numerics.Charges.phase`](Paper/LagCostOrbit.lean#L32) · [`WilliamsSSE.Paper.ShortLag.Numerics.Charges.parameters`](Paper/LagCostOrbit.lean#L41)  
[`WilliamsSSE.Paper.ShortLag.Numerics.Charges.linear_parameter`](Paper/LagCostOrbit.lean#L47) · [`WilliamsSSE.Paper.ShortLag.Numerics.checkU`](Paper/LagDisplay.lean#L276) · [`WilliamsSSE.Paper.ShortLag.Numerics.checkV`](Paper/LagDisplay.lean#L288) · [`WilliamsSSE.Paper.ShortLag.Numerics.bound_orbit_width`](Paper/LagDisplayPath.lean#L173) · [`WilliamsSSE.Paper.ShortLag.Numerics.bound_orbit_inputWidth`](Paper/LagDisplayPath.lean#L223)  
[`WilliamsSSE.Paper.ShortLag.Numerics.bound_orbit_recordBits`](Paper/LagDisplayOrbit.lean#L176) · [`WilliamsSSE.Paper.ShortLag.Numerics.bound_orbit_specBits`](Paper/LagDisplayOrbit.lean#L235) · [`WilliamsSSE.Paper.ShortLag.Numerics.bound_orbit_phaseBits`](Paper/LagDisplayOrbit.lean#L279) · [`WilliamsSSE.Paper.ShortLag.Numerics.bound_orbit_parameter`](Paper/LagDisplayOrbit.lean#L288) · [`WilliamsSSE.Paper.ShortLag.Numerics.bound_orbit_parameter_2`](Paper/LagDisplayLift.lean#L261)  

<a id="claim-21-numwait"></a>

### Section 21.9, wait · Application to the two delay estimates

[TeX line 12023](pdf/sse-decidability-identification.tex#L12023) · [Lean statements](Statements.lean#L3065) · **Direct**

The waiting and rank bounds give a second affine expression. Substituting the widths for the approximation and for the lifted factors yields the two displayed polynomial costs.

**Theorems**  
[`WilliamsSSE.Paper.ShortLag.Numerics.Charges.wait_time`](Paper/LagCostTime.lean#L10) · [`WilliamsSSE.Paper.ShortLag.Numerics.Charges.stage`](Paper/LagCostTime.lean#L15) · [`WilliamsSSE.Paper.ShortLag.Numerics.Charges.delay`](Paper/LagCostTime.lean#L23) · [`WilliamsSSE.Paper.ShortLag.Numerics.Charges.approximation`](Paper/LagCostTime.lean#L31) · [`WilliamsSSE.Paper.ShortLag.Numerics.Charges.lifted_factor`](Paper/LagCostTime.lean#L36)  
[`WilliamsSSE.Paper.ShortLag.Numerics.checkA`](Paper/LagDisplay.lean#L295) · [`WilliamsSSE.Paper.ShortLag.Numerics.checkH`](Paper/LagDisplay.lean#L306) · [`WilliamsSSE.Paper.ShortLag.Numerics.checkS`](Paper/LagDisplay.lean#L314) · [`WilliamsSSE.Paper.ShortLag.Numerics.checkF`](Paper/LagDisplay.lean#L321) · [`WilliamsSSE.Paper.ShortLag.Numerics.bound_orbit_waitingBits`](Paper/LagDisplayDelay.lean#L106)  
[`WilliamsSSE.Paper.ShortLag.Numerics.bound_orbit_timeBits`](Paper/LagDisplayDelay.lean#L153) · [`WilliamsSSE.Paper.ShortLag.Numerics.bound_orbit_stageBits`](Paper/LagDisplayDelay.lean#L180) · [`WilliamsSSE.Paper.ShortLag.Numerics.bound_orbit_polynomial`](Paper/LagDisplayDelay.lean#L189) · [`WilliamsSSE.Paper.ShortLag.Numerics.bound_orbit_waitingBits_2`](Paper/LagDisplayFactors.lean#L107) · [`WilliamsSSE.Paper.ShortLag.Numerics.bound_orbit_timeBits_2`](Paper/LagDisplayFactors.lean#L155)  
[`WilliamsSSE.Paper.ShortLag.Numerics.bound_orbit_stageBits_2`](Paper/LagDisplayFactors.lean#L183) · [`WilliamsSSE.Paper.ShortLag.Numerics.bound_orbit_polynomial_2`](Paper/LagDisplayFactors.lean#L191)  

<a id="claim-21-numtotal"></a>

### Section 21.9, total · The final sum and exponent

[TeX line 12032](pdf/sse-decidability-identification.tex#L12032) · [Lean statements](Statements.lean#L3084) · **Direct**

The sum includes the period and the two deletion lags. The link from the original cost to the last formula is proved before substituting any numerical coefficient. A second calculation bounds the original cost directly.

**Theorems**  
[`WilliamsSSE.Paper.ShortLag.Numerics.Charges.final_sum`](Paper/LagCostTime.lean#L41) · [`WilliamsSSE.Paper.ShortLag.Numerics.checkJ`](Paper/LagDisplay.lean#L327) · [`WilliamsSSE.Paper.ShortLag.Numerics.checkE`](Paper/LagDisplay.lean#L333) · [`WilliamsSSE.Paper.ShortLag.Numerics.bound_corner_elapsedBits`](Paper/LagDisplayTotal.lean#L16) · [`WilliamsSSE.Paper.ShortLag.Numerics.bound_corner_durationBits`](Paper/LagDisplayTotal.lean#L36)  
[`WilliamsSSE.Paper.ShortLag.Numerics.bound_corner_timeBits`](Paper/LagDisplayTotal.lean#L52) · [`WilliamsSSE.Paper.ShortLag.Numerics.bound_corner_costBits`](Paper/LagDisplayTotal.lean#L70) · [`WilliamsSSE.Paper.ShortLag.Numerics.bound_corner_seBits`](Paper/LagDisplayTotal.lean#L91) · [`WilliamsSSE.Paper.ShortLag.Numerics.bound_corner_lagBits`](Paper/LagDisplayTotal.lean#L122) · [`WilliamsSSE.Paper.ShortLag.Numerics.bound_stableOrder_logicalBits`](Paper/LagDisplayTotal.lean#L135)  
[`WilliamsSSE.Paper.ShortLag.Numerics.bound_stableOrder_rawBits`](Paper/LagDisplayTotal.lean#L146) · [`WilliamsSSE.Paper.ShortLag.Numerics.bound_shortLag_liveBits`](Paper/LagDisplayTotal.lean#L156) · [`WilliamsSSE.Paper.ShortLag.Numerics.bound_shortLag_bits`](Paper/LagDisplayTotal.lean#L166) · [`WilliamsSSE.Paper.ShortLag.Numerics.bound_shortLag_polynomial`](Paper/LagDisplayTotal.lean#L180) · [`WilliamsSSE.Paper.ShortLag.Numerics.display`](Paper/LagDisplayTotal.lean#L192)  
[`WilliamsSSE.Paper.ShortLag.Numerics.display_bound`](Paper/LagDisplayTotal.lean#L196) · [`WilliamsSSE.Paper.ShortLag.Numerics.rowE_value`](Paper/LagWorksheet.lean#L271) · [`WilliamsSSE.Paper.ShortLag.Numerics.covers`](Paper/LagWorksheet.lean#L275) · [`WilliamsSSE.Paper.ShortLag.Numerics.rowJ_value`](Paper/LagWorksheet.lean#L264)  

<a id="claim-21-bound"></a>

### Section 21.9, bounded searches · Concrete lag exponent and three bounded searches

[TeX line 12058](pdf/sse-decidability-identification.tex#L12058) · [Lean statements](Statements.lean#L3105) · **Direct**

These tests use the explicit lag, inflate the pair into the enumeration boxes and in the strong cases invoke the proved prescribed-map criterion. The asserted space bound belongs to the separate compiled machine.

**Theorems**  
[`WilliamsSSE.Paper.ShortLag.period_size`](Paper/LagReturn.lean#L16) · [`WilliamsSSE.Paper.ShortLag.explicit`](Paper/LagExplicit.lean#L26) · [`WilliamsSSE.Paper.ShortLag.bound`](Paper/LagTests.lean#L15) · [`Williams.LagSearch.inflate`](Solutions/Sol_WilliamsSSE_direct.lean#L12845) · [`Williams.LagSearch.rect_bound`](Solutions/Sol_WilliamsSSE_direct.lean#L12861)  
[`Williams.LagSearch.normal_pair`](Solutions/Sol_WilliamsSSE_direct.lean#L12867) · [`Williams.LagSearch.forward`](Solutions/Sol_WilliamsSSE_direct.lean#L12878) · [`Williams.LagSearch.shift_decision`](Solutions/Sol_WilliamsSSE_direct.lean#L12927) · [`Williams.LagSearch.strong_decision`](Solutions/Sol_WilliamsSSE_direct.lean#L12961) · [`Williams.LagSearch.finite_integral_search`](Solutions/Sol_WilliamsSSE_direct.lean#L12971)  
[`WilliamsSSE.Paper.ShortLag.shift`](Paper/LagTests.lean#L20) · [`WilliamsSSE.Paper.ShortLag.strong`](Paper/LagTests.lean#L29) · [`WilliamsSSE.Paper.ShortLag.single`](Paper/LagTests.lean#L33)  

**Definitions and data**  
[`WilliamsSSE.Paper.ShortLag.trimBits`](Paper/LagHeight.lean#L23) · [`WilliamsSSE.Paper.ShortLag.periodBits`](Paper/LagReturn.lean#L14) · [`WilliamsSSE.Paper.ShortLag.liveBits`](Paper/LagReturn.lean#L21) · [`WilliamsSSE.Paper.ShortLag.bits`](Paper/LagBounded.lean#L14) · [`WilliamsSSE.Paper.ShortLag.polynomial`](Paper/LagLength.lean#L34)  

<a id="section-22"></a>

## 22. An SSE-based zero-knowledge identification

<a id="claim-22-relation"></a>

### Equation (22.1) · Bounded words and the unbounded SSE relation

[TeX line 12115](pdf/sse-decidability-identification.tex#L12115) · [Lean statements](Statements.lean#L3125) · **Direct**

The direct equalities are over natural numbers. A word contains h + 1 consecutive pairs. The bounds apply to the endpoints and factors, with no bound required on intermediate products. The primitive recursive checker on the decoded endpoints is equivalent to a valid list of exactly twice the security parameter in length.

**Theorems**  
[`SSEID.Chain.sse`](Paper/Chains.lean#L138) · [`SSEID.Circuit.Privacy.statement_sse`](Paper/PublicCopies.lean#L46) · [`SSEID.Circuit.OneProtocol.matrix_word`](Paper/SessionWordCheck.lean#L17) · [`SSEID.Circuit.OneProtocol.decoded_injective`](Paper/SessionWordCheck.lean#L26)  

**Definitions and data**  
[`SSEID.level`](Paper/Endpoint.lean#L17) · [`SSEID.Params.d`](Paper/Parameters.lean#L25) · [`SSEID.Params.steps`](Paper/Parameters.lean#L26) · [`SSEID.Params.h`](Paper/Parameters.lean#L27) · [`SSEID.Params.b`](Paper/Parameters.lean#L28)  
[`SSEID.Protocol.format`](Paper/Residual.lean#L17) · [`SSEID.Chain`](SSEID.lean#L256) · [`SSEID.Protocol.statement`](Paper/Residual.lean#L20) · [`SSEID.Circuit.Encoding.bits`](Paper/WordPacket.lean#L14) · [`SSEID.Circuit.Encoding.decodeWord`](Paper/WordPacket.lean#L25)  
[`SSEID.Circuit.Encoding.bounded`](Paper/WordPacket.lean#L40) · [`SSEID.Circuit.Encoding.validBits`](Paper/BitExperiment.lean#L18) · [`SSEID.Circuit.OneProtocol.Checked`](Paper/SessionWordCheck.lean#L14)  

<a id="claim-22-certificate"></a>

### Section 22.1, exact certificates · Exact agreement of the bounded relation with certificate checking

[TeX line 12125](pdf/sse-decidability-identification.tex#L12125) · [Lean statements](Statements.lean#L3144) · **Direct**

All encodings have the indicated fixed widths. The factor list contains exactly twice the security parameter many steps. The original checker validates these factors at the decoded endpoints in both directions. The two products are unique for that list.

**Theorems**  
[`SSEID.Circuit.Encoding.factor_length`](Paper/FactorList.lean#L24) · [`SSEID.Circuit.Encoding.factor_at`](Paper/FactorList.lean#L27) · [`SSEID.Circuit.Encoding.first_letter`](Paper/FactorList.lean#L44) · [`SSEID.Circuit.Encoding.links`](Paper/FactorLinks.lean#L15) · [`SSEID.Circuit.Encoding.chain_iff`](Paper/FactorLinks.lean#L40)  
[`SSEID.Circuit.Encoding.decode_code`](Paper/FactorCertificate.lean#L17) · [`SSEID.Circuit.Encoding.certificate_length`](Paper/FactorCertificate.lean#L27) · [`SSEID.Circuit.Encoding.checked_bits`](Paper/FactorCertificate.lean#L31) · [`SSEID.Circuit.Encoding.certificate_products`](Paper/FactorCertificate.lean#L41)  

**Definitions and data**  
[`SSEID.Circuit.Encoding.factorList`](Paper/FactorList.lean#L21) · [`SSEID.Circuit.Encoding.endpointsCode`](Paper/FactorCertificate.lean#L20) · [`SSEID.Circuit.Encoding.certificate`](Paper/FactorCertificate.lean#L24)  

<a id="claim-22-hard"></a>

### Equation (22.2) · The exact distributional hypothesis

[TeX line 12155](pdf/sse-decidability-identification.tex#L12155) · [Lean statements](Statements.lean#L3158) · **Conditional**

The circuit receives the two encoded endpoints and uniform coins. The success event checks its actual output against the prescribed relation. It need not return the enrolled witness. The hypothesis is a premise of the security theorem. Testing with the original matrix checker gives the very same finite probability at every parameter and every coin width.

**Theorems**  
[`SSEID.Rates.negligible_iff`](Paper/Asymptotic.lean#L145) · [`SSEID.Circuit.Encoding.issued_bits`](Paper/BitExperiment.lean#L33) · [`SSEID.Circuit.Encoding.bit_iff`](Paper/BitPremise.lean#L36) · [`SSEID.Circuit.normalize_ok`](Paper/SearchHypothesis.lean#L56) · [`SSEID.Circuit.HardSSE.answers`](Paper/SearchHypothesis.lean#L100)  
[`SSEID.Circuit.OneProtocol.same_probability`](Paper/SessionPremise.lean#L20) · [`SSEID.Circuit.OneProtocol.premise_iff`](Paper/SessionPremise.lean#L39)  

**Definitions and data**  
[`SSEID.Circuit.validWidth`](Paper/SearchHypothesis.lean#L19) · [`SSEID.Circuit.issued`](Paper/SearchHypothesis.lean#L21) · [`SSEID.Circuit.HardSSE`](Paper/SearchHypothesis.lean#L27) · [`SSEID.Circuit.Gets`](Paper/Ports.lean#L16) · [`SSEID.Circuit.Builds`](Paper/Gates.lean#L103)  
[`SSEID.Circuit.Fair`](Paper/Scan.lean#L77) · [`SSEID.Circuit.ActiveCost`](Paper/WordCircuit.lean#L36) · [`SSEID.Circuit.LearningCost`](Paper/Privacy.lean#L38) · [`SSEID.Rates.Small`](Paper/Asymptotic.lean#L142) · [`SSEID.Circuit.Encoding.issuedBits`](Paper/BitExperiment.lean#L21)  
[`SSEID.Circuit.Encoding.BitHypothesis`](Paper/BitExperiment.lean#L26) · [`SSEID.Circuit.OneProtocol.checkProbability`](Paper/SessionPremise.lean#L15) · [`SSEID.Circuit.OneProtocol.Premise`](Paper/SessionPremise.lean#L33)  

<a id="claim-22-1"></a>

### Theorem 22.1 · Identification after sequential learning

[PDF p. 168](pdf/sse-decidability-identification.pdf#page=168) · [TeX line 12178](pdf/sse-decidability-identification.tex#L12178) · [Lean statements](Statements.lean#L3180) · **Conditional**

The proof uses one nonuniform circuit family for the public generator. Its only security premise is HardSSE. The error bounds the difference between success and producing a witness in the fresh exchange. The model allows sequential learning with retained state. The bounds for the message-level interface follow from the same generator and the individual gate hypotheses. The circuits supplied by the adversary may send invalid or absent messages. The privacy theorem allows tests on the original tape, complete transcript and final state even if the original verifier discards its own messages. Replaying the incoming fields from the start state recovers both the final state and the records of the whole exchange. OneProtocol.Guarantees also combines the full view, the message experiments and the finite additive inequality for a single choice of generator.

**Theorems**  
[`SSEID.Circuit.identification`](Paper/Identification.lean#L66) · [`SSEID.Circuit.from_generator`](Paper/Identification.lean#L50) · [`SSEID.Circuit.sequential_privacy`](Paper/Privacy.lean#L81) · [`SSEID.Circuit.active_security`](Paper/ActiveSecurity.lean#L56) · [`SSEID.Protocol.Prover.extraction_gap`](Paper/Knowledge.lean#L165)  
[`SSEID.Protocol.knowledgeError_lt`](Paper/Active.lean#L54) · [`SSEID.Protocol.Wire.perfect`](Paper/Wire.lean#L96) · [`SSEID.Params.challenge_error`](Paper/Parameters.lean#L86) · [`SSEID.Circuit.Encoding.result`](Paper/IdentificationResult.lean#L26) · [`SSEID.Circuit.Privacy.identification_auxiliary`](Paper/PublicPrivacy.lean#L34)  
[`SSEID.Circuit.Messages.sequential`](Paper/MessagePrivacy.lean#L37) · [`SSEID.Circuit.Messages.identification`](Paper/MessageActive.lean#L39) · [`SSEID.Circuit.History.rich_real`](Paper/HistoryVerifier.lean#L36) · [`SSEID.Circuit.History.sim_failure`](Paper/HistorySimulator.lean#L19) · [`SSEID.Circuit.History.sim_success`](Paper/HistorySimulator.lean#L24)  
[`SSEID.Circuit.History.sim_forget`](Paper/HistorySimulator.lean#L33) · [`SSEID.Circuit.History.full_view`](Paper/HistoryPrivacy.lean#L21) · [`SSEID.Circuit.History.real_replays`](Paper/HistoryPublic.lean#L19) · [`SSEID.Circuit.History.sim_replays`](Paper/HistoryPublic.lean#L30) · [`SSEID.Circuit.History.framed_real`](Paper/HistoryFramed.lean#L22)  
[`SSEID.Circuit.History.framed_sim`](Paper/HistoryFramed.lean#L30) · [`SSEID.Circuit.History.framed_view`](Paper/HistoryFramed.lean#L42) · [`SSEID.Circuit.OneProtocol.full_privacy`](Paper/SessionGuarantees.lean#L39) · [`SSEID.Circuit.OneProtocol.identification`](Paper/SingleIdentification.lean#L32) · [`SSEID.Circuit.OneProtocol.checked_identification`](Paper/SingleIdentification.lean#L42)  

**Definitions and data**  
[`SSEID.Circuit.Identification`](Paper/Identification.lean#L21) · [`SSEID.Circuit.Encoding.Result`](Paper/IdentificationResult.lean#L14) · [`SSEID.Circuit.Privacy.AuxiliaryPrivacy`](Paper/PublicPrivacy.lean#L15) · [`SSEID.Circuit.History.incoming`](Paper/HistoryReconstruction.lean#L16) · [`SSEID.Circuit.History.rebuild`](Paper/HistoryReconstruction.lean#L33)  
[`SSEID.Circuit.History.Replays`](Paper/HistoryRead.lean#L33) · [`SSEID.Circuit.OneProtocol.FullPrivacy`](Paper/SessionGuarantees.lean#L16) · [`SSEID.Circuit.OneProtocol.Active`](Paper/SessionGuarantees.lean#L33) · [`SSEID.Circuit.OneProtocol.Guarantees`](Paper/SingleIdentification.lean#L16)  

<a id="claim-22-2"></a>

### Lemma 22.2 · Enrollment on every seed

[PDF p. 169](pdf/sse-decidability-identification.pdf#page=169) · [TeX line 12245](pdf/sse-decidability-identification.tex#L12245) · [Lean statements](Statements.lean#L3216) · **Direct**

The fixed-width field parser is a bijection. The word traverses the left path in reverse with exchanged factors, then traverses the right path. The circuit bound covers both the public pair and the word for all seeds. The combined theorem gives strict positivity and the precise certificate length on every generated seed. The relation on arbitrary endpoint strings allows zeros.

**Theorems**  
[`SSEID.Enrollment.word_length`](Paper/Enrollment.lean#L126) · [`SSEID.Enrollment.Path.back`](Paper/Chains.lean#L74) · [`SSEID.Enrollment.Path.append`](Paper/Chains.lean#L69) · [`SSEID.Enrollment.Path.chain`](Paper/Chains.lean#L124) · [`SSEID.Codec.fromCoins_correct`](Paper/Encoding.lean#L57)  
[`SSEID.Protocol.key_statement`](Paper/Residual.lean#L109) · [`SSEID.Enrollment.keygen_sse`](Paper/Enrollment.lean#L163) · [`SSEID.Circuit.enrollment`](Paper/EnrollmentCircuit.lean#L95) · [`SSEID.Circuit.Encoding.uniform_seed`](Paper/KeyLaw.lean#L17) · [`SSEID.Circuit.Encoding.independent`](Paper/KeyLaw.lean#L24)  
[`SSEID.Circuit.Encoding.independent_fields`](Paper/KeyLaw.lean#L36) · [`SSEID.Circuit.Encoding.correct`](Paper/KeyPacket.lean#L16) · [`SSEID.Circuit.Encoding.key_size`](Paper/KeyPacket.lean#L24) · [`SSEID.Circuit.Encoding.issued_seed`](Paper/EnrollmentAll.lean#L23) · [`SSEID.Circuit.Encoding.enrollment_all`](Paper/EnrollmentAll.lean#L34)  

**Definitions and data**  
[`SSEID.Codec.seed`](Paper/Encoding.lean#L49) · [`SSEID.Enrollment.Seed`](Paper/Enrollment.lean#L21) · [`SSEID.Enrollment.initial`](Paper/Enrollment.lean#L36) · [`SSEID.Enrollment.State.pick`](Paper/Choices.lean#L164) · [`SSEID.Enrollment.walk`](Paper/Enrollment.lean#L84)  
[`SSEID.Enrollment.leftRun`](Paper/Enrollment.lean#L111) · [`SSEID.Enrollment.rightRun`](Paper/Enrollment.lean#L114) · [`SSEID.Enrollment.word`](Paper/Enrollment.lean#L117) · [`SSEID.Circuit.Encoding.Issued`](Paper/EnrollmentAll.lean#L15)  

<a id="claim-22-width"></a>

### Equation (22.3) · Choice count, positivity and bit bounds

[TeX line 12265](pdf/sse-decidability-identification.tex#L12265) · [Lean statements](Statements.lean#L3242) · **Combined**

The integer noise bounds are two strict inequalities. The bound on an updated state and the two factor bounds are separate lemmas. The circuit implements the same modular choice rule, including the exclusion of an immediate reversal.

**Theorems**  
[`SSEID.Enrollment.State.lower`](Paper/Choices.lean#L117) · [`SSEID.Enrollment.State.menu_size`](Paper/Choices.lean#L148) · [`SSEID.Enrollment.State.pick_spec`](Paper/Choices.lean#L171) · [`SSEID.Enrollment.State.pick_surjective`](Paper/Choices.lean#L176) · [`SSEID.Enrollment.State.dot_update`](Paper/Walk.lean#L72)  
[`SSEID.Enrollment.State.factor_step`](Paper/Chains.lean#L55) · [`SSEID.Enrollment.initial_bounded`](Paper/Enrollment.lean#L51) · [`SSEID.Enrollment.initial_odd`](Paper/Enrollment.lean#L58) · [`SSEID.Enrollment.Bounded.update`](Paper/Bounds.lean#L123) · [`SSEID.Enrollment.Bounded.mat`](Paper/Bounds.lean#L135)  
[`SSEID.Enrollment.Bounded.factors`](Paper/Bounds.lean#L166) · [`SSEID.Params.entry_capacity`](Paper/Parameters.lean#L77) · [`SSEID.Enrollment.walk_correct`](Paper/Enrollment.lean#L95) · [`SSEID.Circuit.Gets.remainder`](Paper/IndexArithmetic.lean#L71) · [`SSEID.Circuit.Gets.selectMove`](Paper/SamplerState.lean#L79)  

**Definitions and data**  
[`SSEID.Enrollment.Bounded`](Paper/Bounds.lean#L27) · [`SSEID.Enrollment.vecLimit`](Paper/Bounds.lean#L24) · [`SSEID.Enrollment.errLimit`](Paper/Bounds.lean#L25)  

<a id="claim-22-3"></a>

### Lemma 22.3 · A one-bit generator under the one-way hypothesis

[PDF p. 170](pdf/sse-decidability-identification.pdf#page=170) · [TeX line 12335](pdf/sse-decidability-identification.tex#L12335) · [Lean statements](Statements.lean#L3262) · **Direct**

The generator implication takes an arbitrary length-preserving family and the hypothesis in OneWay. The application to enrollment uses a separate padding argument. The seed length at index n is n + 2. The two smaller lengths can use the fixed zero output.

**Theorems**  
[`SSEID.Hill.one_bit`](Paper/OneBit.lean#L60) · [`SSEID.Circuit.oneBitTheorem`](Paper/Identification.lean#L64) · [`SSEID.Endpoint.output_law`](Paper/Endpoint.lean#L108) · [`SSEID.Endpoint.inversion_bound`](Paper/Endpoint.lean#L137) · [`SSEID.Endpoint.inversion_negligible`](Paper/Lengths.lean#L110)  
[`SSEID.Circuit.padded_size`](Paper/PaddedCircuit.lean#L64) · [`SSEID.Circuit.HardSSE.oneWay`](Paper/PaddedCircuit.lean#L93)  

**Definitions and data**  
[`SSEID.Circuit.OneWay`](Paper/PaddedCircuit.lean#L85) · [`SSEID.Circuit.Secure`](Paper/Distinguisher.lean#L52) · [`SSEID.Circuit.OneSize`](Paper/BlockCircuit.lean#L85)  

<a id="claim-22-bit"></a>

### Equation (22.4) · One conditional bit

[TeX line 12386](pdf/sse-decidability-identification.tex#L12386) · [Lean statements](Statements.lean#L3274) · **Combined**

The side information is an arbitrary function of the sampled input. The circuit statement fixes advice before the input is drawn. The finite estimate uses Q equal to two to the power k.

**Theorems**  
[`SSEID.Hill.two_rows`](Paper/AffineSamples.lean#L26) · [`SSEID.Hill.sample_square`](Paper/AffineSamples.lean#L35) · [`SSEID.Hill.sample_bound`](Paper/AffineSamples.lean#L59) · [`SSEID.Hill.goldreich_levin`](Paper/GoldreichLevin.lean#L60) · [`SSEID.Hill.score_rate`](Paper/BitBias.lean#L45)  
[`SSEID.Hill.fibre_loss`](Paper/FibreLoss.lean#L52) · [`SSEID.Hill.conditional_bit`](Paper/ConditionalBit.lean#L73) · [`SSEID.Hill.compute_reduced`](Paper/ReductionCost.lean#L45)  

**Definitions and data**  
[`SSEID.Hill.eligible`](Paper/FibreLoss.lean#L15) · [`SSEID.Hill.eligible_gap`](Paper/ConditionalBit.lean#L18)  

<a id="claim-22-blocks"></a>

### Equation (22.5) · Compression, block widths and total loss

[TeX line 12517](pdf/sse-decidability-identification.tex#L12517) · [Lean statements](Statements.lean#L3286) · **Combined**

The compression bound includes the public diagonal seed. The weight and concentration lemmas give the available output length. The summed finite loss precedes the asymptotic estimate.

**Theorems**  
[`SSEID.Hill.leftover`](Paper/Leftover.lean#L52) · [`SSEID.Hill.weight_lower`](Paper/FibreWeights.lean#L41) · [`SSEID.Hill.expected_total`](Paper/BitBudget.lean#L45) · [`SSEID.Hill.payload_lower`](Paper/BitBudget.lean#L58) · [`SSEID.Hill.product_tail`](Paper/Tilt.lean#L40)  
[`SSEID.Hill.tail`](Paper/Concentration.lean#L63) · [`SSEID.Hill.first_gap`](Paper/BlockSource.lean#L48) · [`SSEID.Hill.later_gap`](Paper/BlockSource.lean#L54) · [`SSEID.Hill.block_security`](Paper/BlockSecurity.lean#L48) · [`SSEID.Hill.poly_reduction`](Paper/ReductionCost.lean#L52)  
[`SSEID.Hill.tunable`](Paper/GeneratorError.lean#L45) · [`SSEID.Hill.secure_blocks`](Paper/SourceSecurity.lean#L31)  

**Definitions and data**  
[`SSEID.Hill.width`](Paper/Concentration.lean#L21) · [`SSEID.Hill.generate`](Paper/BlockSource.lean#L32) · [`SSEID.Hill.loss`](Paper/BlockSecurity.lean#L45)  

<a id="claim-22-length"></a>

### Section 22.3, lengths · From block lengths to all parameters and full pads

[TeX line 12531](pdf/sse-decidability-identification.tex#L12531) · [Lean statements](Statements.lean#L3303) · **Combined**

The extension retains an independent unused suffix, then projects to the required width. A finite interval maximum transfers negligibility. Repeated expansion charges one single-step advantage per emitted bit.

**Theorems**  
[`SSEID.Hill.stretch`](Paper/SourceLayout.lean#L49) · [`SSEID.Hill.sized`](Paper/SourceLayout.lean#L56) · [`SSEID.Hill.member`](Paper/SeedScale.lean#L46) · [`SSEID.Hill.proj_uniform`](Paper/PublicPrefix.lean#L42) · [`SSEID.Hill.at_length`](Paper/OneBit.lean#L27)  
[`SSEID.Hill.family_size`](Paper/OneBit.lean#L34) · [`SSEID.Hill.family_secure`](Paper/OneBit.lean#L44) · [`SSEID.Stretch.pad_gap`](Paper/Stretch.lean#L92) · [`SSEID.Circuit.OneSize.stretch`](Paper/BlockCircuit.lean#L92)  

**Definitions and data**  
[`SSEID.Hill.budgetLen`](Paper/SourceLayout.lean#L54) · [`SSEID.Hill.index`](Paper/SeedScale.lean#L22) · [`SSEID.Hill.extend`](Paper/PublicPrefix.lean#L74) · [`SSEID.Stretch.generator`](Paper/Stretch.lean#L89)  

<a id="claim-22-quadratic"></a>

### Equation (22.6) · The ordered residual system

[TeX line 12583](pdf/sse-decidability-identification.tex#L12583) · [Lean statements](Statements.lean#L3318) · **Direct**

The residuals use digit coordinates, the first and last products, and all intervening products. The gate and bit layouts specify the serialization. All arithmetic in the shares takes place in the stated residue ring.

**Theorems**  
[`SSEID.Codec.side_order`](Paper/Encoding.lean#L80) · [`SSEID.residual_quad`](SSEID.lean#L225) · [`SSEID.Protocol.quadratic`](Paper/Residual.lean#L26) · [`SSEID.Circuit.Gets.quadratic`](Paper/QuadraticCircuit.lean#L74)  

**Definitions and data**  
[`SSEID.Params.w`](Paper/Parameters.lean#L35) · [`SSEID.Params.n`](Paper/Parameters.lean#L36) · [`SSEID.Params.q`](Paper/Parameters.lean#L37) · [`SSEID.Codec.index`](Paper/Encoding.lean#L74) · [`SSEID.Codec.gates`](Paper/Encoding.lean#L99)  
[`SSEID.decode`](SSEID.lean#L59) · [`SSEID.entry`](SSEID.lean#L203) · [`SSEID.residual`](SSEID.lean#L207) · [`SSEID.Protocol.F`](Paper/Residual.lean#L23)  

<a id="claim-22-4"></a>

### Lemma 22.4 · Zeros and the three local equations

[PDF p. 174](pdf/sse-decidability-identification.pdf#page=174) · [TeX line 12593](pdf/sse-decidability-identification.tex#L12593) · [Lean statements](Statements.lean#L3333) · **Direct**

The two maps in the equivalence between zeros and words are decoding and encoding. The sharing identity holds for arbitrary shares and masks without dividing by two.

**Theorems**  
[`SSEID.is_bit`](SSEID.lean#L36) · [`SSEID.decode_bound`](SSEID.lean#L62) · [`SSEID.dot_bound`](SSEID.lean#L95) · [`SSEID.exact_eq`](SSEID.lean#L108) · [`SSEID.Params.capacity`](Paper/Parameters.lean#L67)  
[`SSEID.residual_iff`](SSEID.lean#L266) · [`SSEID.Protocol.zeros`](Paper/Residual.lean#L30) · [`SSEID.Protocol.read_encode`](Paper/Residual.lean#L53) · [`SSEID.three_add`](SSEID.lean#L162) · [`SSEID.Protocol.message_sum`](Paper/Round.lean#L88)  

**Definitions and data**  
[`SSEID.Protocol.encode`](Paper/Residual.lean#L37) · [`SSEID.Protocol.zeroEquiv`](Paper/Residual.lean#L92) · [`SSEID.ans`](SSEID.lean#L159) · [`SSEID.Protocol.localY`](Paper/Round.lean#L63)  

<a id="claim-22-5"></a>

### Lemma 22.5 · One verifier string for the session

[PDF p. 174](pdf/sse-decidability-identification.pdf#page=174) · [TeX line 12642](pdf/sse-decidability-identification.tex#L12642) · [Lean statements](Statements.lean#L3349) · **Direct**

The bad event depends only on the public generator and verifier string. Outside it the view is unique. Distinct seeds for the same view are permitted. The hiding inequality is a sum of two distinguishing advantages.

**Theorems**  
[`SSEID.Binding.toe_uniform`](Paper/Commitment.lean#L18) · [`SSEID.Binding.bad_card`](Binding.lean#L197) · [`SSEID.Binding.bad_probability`](Paper/Commitment.lean#L27) · [`SSEID.Binding.hiding_gap`](Paper/Commitment.lean#L43) · [`SSEID.Protocol.session_binding`](Paper/Commitment.lean#L66)  
[`SSEID.Protocol.view_unique`](Paper/Commitment.lean#L70) · [`SSEID.Protocol.frame_gap`](Paper/Hybrid.lean#L61)  

**Definitions and data**  
[`SSEID.Codec.view`](Paper/Encoding.lean#L109) · [`SSEID.Binding.tap`](Binding.lean#L26) · [`SSEID.Binding.toe`](Binding.lean#L29) · [`SSEID.Binding.commit`](Binding.lean#L112) · [`SSEID.Protocol.commitment`](Paper/Commitment.lean#L63)  

<a id="claim-22-messages"></a>

### Section 22.6 · Exchange, acceptance and perfect completeness

[TeX line 12677](pdf/sse-decidability-identification.tex#L12677) · [Lean statements](Statements.lean#L3363) · **Direct**

The natural numbers 0 and 3 select the first position. Malformed or missing messages are represented by absent replies and silent steps at the protocol interface. The full transcript check and the interactive acceptance probability have distinct completeness proofs. At the list-of-bits boundary the prover rejects unexpected events, forgets the openings after one response and never answers an old round again. A round number denotes the message slot in the sequential experiment. Each accepted stream has one accepted decoding and the declared length. Screening before issuing a challenge has the same acceptance recursion. The tape of each valid binary channel exchange replays through the prover and verifier. A presence bit distinguishes a missing message. A length check and fixed payload wires suffice at the parser. Out-of-range addresses miss all slots, and the slot bits rotate at each step.

**Theorems**  
[`SSEID.Protocol.completeness_word`](Paper/Round.lean#L106) · [`SSEID.Protocol.Wire.verifies_exchange`](Paper/Wire.lean#L70) · [`SSEID.Protocol.Wire.perfect`](Paper/Wire.lean#L96) · [`SSEID.Circuit.Encoding.completeness`](Paper/SessionPacket.lean#L31) · [`SSEID.Circuit.Encoding.enrollment_complete`](Paper/SessionPacket.lean#L36)  
[`SSEID.Protocol.Wire.Framed.width`](Paper/FramedFields.lean#L20) · [`SSEID.Protocol.Wire.Framed.malformed`](Paper/FramedFields.lean#L23) · [`SSEID.Protocol.Wire.Framed.round_trip`](Paper/FramedFields.lean#L28) · [`SSEID.Protocol.Wire.Framed.parsed`](Paper/FramedFields.lean#L36) · [`SSEID.Protocol.Wire.Framed.order`](Paper/FramedOrdering.lean#L19)  
[`SSEID.Protocol.Wire.Framed.missing`](Paper/FramedTraffic.lean#L36) · [`SSEID.Protocol.Wire.Framed.once`](Paper/FramedOnce.lean#L13) · [`SSEID.Protocol.Wire.Framed.discard`](Paper/FramedOnce.lean#L26) · [`SSEID.Protocol.Wire.Framed.closed_forever`](Paper/FramedOnce.lean#L32) · [`SSEID.Protocol.Wire.Framed.screened`](Paper/FramedVerifier.lean#L16)  
[`SSEID.Protocol.Wire.Framed.packet_iff`](Paper/FramedVerifier.lean#L33) · [`SSEID.Protocol.Wire.Framed.review_iff`](Paper/FramedReview.lean#L24) · [`SSEID.Protocol.Wire.Framed.review_image`](Paper/FramedRecovery.lean#L21) · [`SSEID.Protocol.Wire.Framed.accepted_size`](Paper/FramedRecovery.lean#L35) · [`SSEID.Protocol.Wire.Framed.length_exact`](Paper/FramedLength.lean#L18)  
[`SSEID.Protocol.Wire.Framed.early_eq`](Paper/FramedEarly.lean#L25) · [`SSEID.Protocol.Wire.Framed.next_equation`](Paper/FramedEarly.lean#L39) · [`SSEID.Protocol.Wire.Framed.executes_iff`](Paper/FramedSession.lean#L20) · [`SSEID.Protocol.Wire.Framed.accept_run`](Paper/FramedSession.lean#L32) · [`SSEID.Protocol.Wire.Framed.replay_channel`](Paper/FramedChannel.lean#L15)  
[`SSEID.Protocol.Wire.Framed.replay_enrollment`](Paper/FramedChannel.lean#L24) · [`SSEID.Circuit.Messages.write_gates`](Paper/MessagePayload.lean#L30) · [`SSEID.Circuit.Messages.parse_gates`](Paper/MessagePayload.lean#L44) · [`SSEID.Circuit.Messages.length_bits`](Paper/MessageBinary.lean#L17) · [`SSEID.Circuit.Messages.address_bits`](Paper/MessageBinary.lean#L30)  
[`SSEID.Circuit.Messages.hit_address`](Paper/MessageBinary.lean#L44) · [`SSEID.Circuit.Messages.outside_address`](Paper/MessageBinary.lean#L48) · [`SSEID.Circuit.Messages.query_gates`](Paper/MessageAddress.lean#L40) · [`SSEID.Circuit.Messages.advance_index`](Paper/MessageShift.lean#L15) · [`SSEID.Circuit.Messages.slot_bit`](Paper/MessageShift.lean#L25)  

**Definitions and data**  
[`SSEID.Protocol.openings`](Paper/Round.lean#L56) · [`SSEID.Protocol.message`](Paper/Round.lean#L68) · [`SSEID.Protocol.position`](Paper/Round.lean#L23) · [`SSEID.Protocol.checks`](Paper/Round.lean#L78) · [`SSEID.Protocol.Wire.exchange`](Paper/Wire.lean#L64)  
[`SSEID.Protocol.Wire.participant`](Paper/Wire.lean#L77) · [`SSEID.Protocol.Plan`](Paper/Sequential.lean#L44) · [`SSEID.Protocol.Node`](Paper/Trial.lean#L16) · [`SSEID.Protocol.Node.label`](Paper/Trial.lean#L25) · [`SSEID.Protocol.Prover`](Paper/Knowledge.lean#L17)  
[`SSEID.Circuit.Encoding.channel`](Paper/SessionPacket.lean#L22) · [`SSEID.Circuit.Encoding.accepts`](Paper/SessionPacket.lean#L27) · [`SSEID.Protocol.Wire.Framed.write`](Paper/FramedFields.lean#L15) · [`SSEID.Protocol.Wire.Framed.parse`](Paper/FramedFields.lean#L17) · [`SSEID.Protocol.Wire.Framed.Event`](Paper/FramedStep.lean#L15)  
[`SSEID.Protocol.Wire.Framed.State`](Paper/FramedStep.lean#L21) · [`SSEID.Protocol.Wire.Framed.step`](Paper/FramedStep.lean#L36) · [`SSEID.Protocol.Wire.Framed.expected`](Paper/FramedOrdering.lean#L13) · [`SSEID.Protocol.Wire.Framed.screen`](Paper/FramedVerifier.lean#L13) · [`SSEID.Protocol.Wire.Framed.packet`](Paper/FramedVerifier.lean#L29)  
[`SSEID.Protocol.Wire.Framed.review`](Paper/FramedReview.lean#L20) · [`SSEID.Protocol.Wire.Framed.RunsRound`](Paper/FramedPacket.lean#L21) · [`SSEID.Protocol.Wire.Framed.Executes`](Paper/FramedSession.lean#L16) · [`SSEID.Circuit.Messages.payload`](Paper/MessagePayload.lean#L23)  

<a id="claim-22-6"></a>

### Lemma 22.6 · Distribution of the visible data

[PDF p. 175](pdf/sse-decidability-identification.pdf#page=175) · [TeX line 12711](pdf/sse-decidability-identification.tex#L12711) · [Lean statements](Statements.lean#L3424) · **Direct**

The equality holds against every rational test of the observed data. Erasing the unexposed commitment leaves the two openings, their commitments and all three public vectors.

**Theorems**  
[`SSEID.Protocol.honest_rotate`](Paper/Pair.lean#L53) · [`SSEID.Protocol.pair_identity`](Paper/Pair.lean#L81) · [`SSEID.Protocol.erase_local`](Paper/Pair.lean#L103) · [`SSEID.Protocol.erase_simulated`](Paper/Pair.lean#L107) · [`SSEID.Protocol.exact_marginal`](Paper/Pair.lean#L112)  

**Definitions and data**  
[`SSEID.Protocol.rotate`](Paper/Round.lean#L32) · [`SSEID.rotatePair`](SSEID.lean#L334) · [`SSEID.Protocol.replaceMask`](Paper/Pair.lean#L70) · [`SSEID.Protocol.observed`](Paper/Pair.lean#L99)  

<a id="claim-22-sim"></a>

### Equation (22.10) · Sequential simulation with a fixed trial cap

[TeX line 12778](pdf/sse-decidability-identification.tex#L12778) · [Lean statements](Statements.lean#L3435) · **Direct**

One optional state records simulator failure. Exact tape laws identify the finite experiments with the probability recursions. The simulator uses the public instance, verifier, initial state and fresh randomness. A framed verifier can choose any request after the six first fields, including a missing, out-of-order or incorrectly sized request. Fixing the tapes gives equality with the typed model for both real interaction and simulation. Each block of rounds resets the header. The verifier retains its own state. The family theorem measures the verifier operations by Privacy.Cost on the parsed interface and lets the observer see the retained registers. The transcript stores every preceding state, the header and first message on live slots, and the optional labelled reply. Inserting one row per slot retains the initial verifier tape. Projecting away the history gives exactly the old run and the old failure event on the same tapes.

**Theorems**  
[`SSEID.Protocol.Node.cap_gap`](Paper/Trial.lean#L113) · [`SSEID.Protocol.Plan.simulation_gap`](Paper/Sequential.lean#L144) · [`SSEID.Protocol.Plan.learn_law`](Paper/Tapes.lean#L85) · [`SSEID.Protocol.Plan.interact_law`](Paper/Tapes.lean#L104) · [`SSEID.Protocol.Learning.diff_law`](Paper/PublicTape.lean#L92)  
[`SSEID.Protocol.Learning.bound`](Paper/Experiments.lean#L69) · [`SSEID.Protocol.learning_reduction`](Paper/Reduction.lean#L48) · [`SSEID.Circuit.simulator_size`](Paper/Privacy.lean#L25) · [`SSEID.Circuit.LearningCost.testable`](Paper/Privacy.lean#L66) · [`SSEID.Circuit.sequential_privacy`](Paper/Privacy.lean#L81)  
[`SSEID.Circuit.Privacy.worst`](Paper/PublicCopies.lean#L38) · [`SSEID.Circuit.Privacy.public_simulator`](Paper/PublicPlan.lean#L42) · [`SSEID.Circuit.Privacy.advantage_eq`](Paper/PublicTest.lean#L55) · [`SSEID.Circuit.Privacy.simultaneous`](Paper/PublicWorst.lean#L19) · [`SSEID.Circuit.Privacy.inverse_powers`](Paper/PublicWorst.lean#L29)  
[`SSEID.Protocol.Wire.Framed.setup`](Paper/FramedSchedule.lean#L31) · [`SSEID.Protocol.Wire.Framed.read_out`](Paper/FramedQueries.lean#L26) · [`SSEID.Protocol.Wire.Framed.label_agrees`](Paper/FramedNode.lean#L24) · [`SSEID.Protocol.Wire.Framed.tick_eq`](Paper/FramedNode.lean#L40) · [`SSEID.Protocol.Wire.Framed.run_eq`](Paper/FramedLearning.lean#L17)  
[`SSEID.Protocol.Wire.Framed.run_law`](Paper/FramedLearning.lean#L25) · [`SSEID.Protocol.Wire.Framed.sequential_gap`](Paper/FramedLearning.lean#L29) · [`SSEID.Protocol.Wire.Framed.silent`](Paper/FramedClock.lean#L41) · [`SSEID.Protocol.Wire.Framed.clock`](Paper/FramedBoundary.lean#L13) · [`SSEID.Protocol.Wire.Framed.boundary`](Paper/FramedBoundary.lean#L30)  
[`SSEID.Protocol.Wire.Framed.retry_eq`](Paper/FramedTrial.lean#L43) · [`SSEID.Protocol.Wire.Framed.simulate_eq`](Paper/FramedSimulation.lean#L22) · [`SSEID.Protocol.Wire.Framed.simulation_gap`](Paper/FramedSimulation.lean#L34) · [`SSEID.Protocol.Wire.Framed.real_output`](Paper/FramedViews.lean#L37) · [`SSEID.Protocol.Wire.Framed.simulated_output`](Paper/FramedViews.lean#L42)  
[`SSEID.Protocol.Wire.Framed.privacy`](Paper/FramedPrivacy.lean#L20) · [`SSEID.Circuit.History.post_sample`](Paper/HistoryNode.lean#L27) · [`SSEID.Circuit.History.Compatible.interact`](Paper/HistoryProject.lean#L22) · [`SSEID.Circuit.History.Compatible.learn`](Paper/HistoryProject.lean#L32) · [`SSEID.Circuit.History.forget`](Paper/HistoryLog.lean#L31)  
[`SSEID.Circuit.History.received`](Paper/HistoryLog.lean#L50) · [`SSEID.Circuit.History.real_length`](Paper/HistoryLength.lean#L43) · [`SSEID.Circuit.History.sim_length`](Paper/HistoryLength.lean#L48) · [`SSEID.Circuit.History.complete`](Paper/HistoryBuffer.lean#L30) · [`SSEID.Circuit.History.last_empty`](Paper/HistoryBuffer.lean#L35)  
[`SSEID.Circuit.History.image_inj`](Paper/HistoryBuffer.lean#L39) · [`SSEID.Circuit.History.real`](Paper/HistoryExact.lean#L16) · [`SSEID.Circuit.History.failure`](Paper/HistoryExact.lean#L28) · [`SSEID.Circuit.History.success`](Paper/HistoryExact.lean#L36)  

**Definitions and data**  
[`SSEID.Protocol.Plan.epsilon`](Paper/Sequential.lean#L96) · [`SSEID.Circuit.simulator`](Paper/Privacy.lean#L21) · [`SSEID.Circuit.Privacy.TrueCase`](Paper/PublicCopies.lean#L17) · [`SSEID.Circuit.Privacy.Cost`](Paper/PublicPlan.lean#L24) · [`SSEID.Circuit.Privacy.simulate`](Paper/PublicPlan.lean#L32)  
[`SSEID.Circuit.Privacy.realView`](Paper/PublicPlan.lean#L36) · [`SSEID.Circuit.Privacy.advantage`](Paper/PublicTest.lean#L34) · [`SSEID.Protocol.Wire.Framed.Peer`](Paper/FramedPeer.lean#L17) · [`SSEID.Protocol.Wire.Framed.Memory`](Paper/FramedPeer.lean#L25) · [`SSEID.Protocol.Wire.Framed.tick`](Paper/FramedSchedule.lean#L45)  
[`SSEID.Protocol.Wire.Framed.plan`](Paper/FramedNode.lean#L18) · [`SSEID.Protocol.Wire.Framed.run`](Paper/FramedLearning.lean#L13) · [`SSEID.Protocol.Wire.Framed.tryOne`](Paper/FramedTrial.lean#L15) · [`SSEID.Protocol.Wire.Framed.simulate`](Paper/FramedSimulation.lean#L13) · [`SSEID.Protocol.Wire.Framed.Strategy`](Paper/FramedViews.lean#L16)  
[`SSEID.Protocol.Wire.Framed.compiled`](Paper/FramedViews.lean#L22) · [`SSEID.Protocol.Wire.Framed.realOutput`](Paper/FramedViews.lean#L26) · [`SSEID.Protocol.Wire.Framed.simulatedOutput`](Paper/FramedViews.lean#L32) · [`SSEID.Circuit.History.Row`](Paper/HistoryLog.lean#L16) · [`SSEID.Circuit.History.note`](Paper/HistoryLog.lean#L21)  
[`SSEID.Circuit.History.watch`](Paper/HistoryLog.lean#L26) · [`SSEID.Circuit.History.collect`](Paper/HistoryLog.lean#L48) · [`SSEID.Circuit.History.Buffer`](Paper/HistoryBuffer.lean#L15) · [`SSEID.Circuit.History.image`](Paper/HistoryBuffer.lean#L18) · [`SSEID.Circuit.History.push`](Paper/HistoryBuffer.lean#L21)  

<a id="claim-22-extract"></a>

### Equation (22.11) · Extraction from the four challenge responses

[TeX line 12840](pdf/sse-decidability-identification.tex#L12840) · [Lean statements](Statements.lean#L3506) · **Direct**

For each fixed initial state the finite probability of acceptance is at most the probability of outputting a valid word plus the two errors. Coverage uses the three positions, with four raw challenges. A successful output has a unique fixed-width encoding of the returned factors. The gap uses the acceptance event of the original matrix checker on that encoding.

**Theorems**  
[`SSEID.Protocol.three_checks`](Paper/Round.lean#L116) · [`SSEID.pass_bound`](SSEID.lean#L384) · [`SSEID.survivor_bound`](SSEID.lean#L394) · [`SSEID.Protocol.Prover.candidate_valid`](Paper/Knowledge.lean#L67) · [`SSEID.Protocol.Prover.uncovered`](Paper/Knowledge.lean#L128)  
[`SSEID.Protocol.Prover.extraction_gap`](Paper/Knowledge.lean#L165) · [`SSEID.Protocol.Prover.finite_extraction`](Paper/ExtractionTape.lean#L93) · [`SSEID.Circuit.ReadsProver.extractFinal`](Paper/FinalCircuit.lean#L82) · [`SSEID.Circuit.OneProtocol.certified_iff`](Paper/SessionWordCheck.lean#L36) · [`SSEID.Circuit.OneProtocol.certificate_gap`](Paper/SessionWordBound.lean#L17)  

**Definitions and data**  
[`SSEID.Protocol.Prover.extractWord`](Paper/ExtractionTape.lean#L80) · [`SSEID.Circuit.OneProtocol.Certified`](Paper/SessionWordCheck.lean#L33)  

<a id="claim-22-impersonate"></a>

### Equation (22.12) · Active experiment and loss

[TeX line 12859](pdf/sse-decidability-identification.tex#L12859) · [Lean statements](Statements.lean#L3520) · **Direct**

The reduction first simulates learning and then uses the extractor in a fresh attempt. Its word-producing circuit receives only the sampled endpoints and independent coins. The final negligibility implication assumes HardSSE. A claimant sends optional bit lists. The verifier parses and screens before issuing a challenge. The resulting acceptance probability equals that in the typed experiment. The learning tape, retained state and independent fresh session are explicit in probability. The security theorem uses the same ActiveCost condition on the compiled party.

**Theorems**  
[`SSEID.Protocol.Adversary.per_key`](Paper/Active.lean#L93) · [`SSEID.Protocol.Adversary.active_bound`](Paper/Active.lean#L132) · [`SSEID.Protocol.Adversary.public_bound`](Paper/PublicTape.lean#L75) · [`SSEID.Protocol.Attempt.bound`](Paper/Experiments.lean#L120) · [`SSEID.Protocol.active_reduction`](Paper/Reduction.lean#L68)  
[`SSEID.Circuit.HardSSE.word`](Paper/WordCircuit.lean#L78) · [`SSEID.Rates.active`](Paper/Asymptotic.lean#L102) · [`SSEID.Circuit.active_security`](Paper/ActiveSecurity.lean#L56) · [`SSEID.Protocol.Wire.Framed.check_eq`](Paper/FramedClaimant.lean#L41) · [`SSEID.Protocol.Wire.Framed.proceed_eq`](Paper/FramedAccept.lean#L23)  
[`SSEID.Protocol.Wire.Framed.fresh_eq`](Paper/FramedAccept.lean#L36) · [`SSEID.Protocol.Wire.Framed.additive`](Paper/FramedAccept.lean#L41) · [`SSEID.Protocol.Wire.Framed.probability_eq`](Paper/FramedTraining.lean#L43) · [`SSEID.Protocol.Wire.Framed.active`](Paper/FramedActive.lean#L15) · [`SSEID.Protocol.Wire.Framed.framed_identification`](Paper/FramedActive.lean#L25)  

**Definitions and data**  
[`SSEID.Protocol.activeError`](Paper/Active.lean#L57) · [`SSEID.Protocol.Adversary.wordProcedure`](Paper/PublicTape.lean#L29) · [`SSEID.Protocol.Wire.Framed.Claimant`](Paper/FramedClaimant.lean#L15) · [`SSEID.Protocol.Wire.Framed.typed`](Paper/FramedClaimant.lean#L23) · [`SSEID.Protocol.Wire.Framed.checkStep`](Paper/FramedClaimant.lean#L30)  
[`SSEID.Protocol.Wire.Framed.fresh`](Paper/FramedAccept.lean#L20) · [`SSEID.Protocol.Wire.Framed.Scenario`](Paper/FramedTraining.lean#L13) · [`SSEID.Protocol.Wire.Framed.trialPlan`](Paper/FramedTraining.lean#L27) · [`SSEID.Protocol.Wire.Framed.probability`](Paper/FramedTraining.lean#L35)  

<a id="claim-22-communication"></a>

### Equation (22.13) · Exact length and power bounds

[TeX line 12878](pdf/sse-decidability-identification.tex#L12878) · [Lean statements](Statements.lean#L3546) · **Direct**

The successful exchange includes a single verifier string and the raw challenges. An explicit bit equivalence gives the transcript length. The parameter-one example checks the four printed sizes.

**Theorems**  
[`SSEID.Params.dim_pow`](Paper/Cost.lean#L24) · [`SSEID.Params.width_bounds`](Paper/Cost.lean#L30) · [`SSEID.Params.word_bounds`](Paper/Cost.lean#L84) · [`SSEID.Params.output_bound`](Paper/Cost.lean#L98) · [`SSEID.Params.view_bounds`](Paper/Cost.lean#L106)  
[`SSEID.Params.communication_bounds`](Paper/Cost.lean#L114) · [`SSEID.Params.sample_sizes`](Paper/Parameters.lean#L96) · [`SSEID.Protocol.Wire.coins_uniform`](Paper/Wire.lean#L51) · [`SSEID.Protocol.Wire.bits`](Paper/Wire.lean#L48) · [`SSEID.Circuit.Encoding.uniform_draw`](Paper/SessionPacket.lean#L49)  

**Definitions and data**  
[`SSEID.Params.endpointBits`](Paper/Parameters.lean#L32) · [`SSEID.Params.proverCoins`](Paper/Parameters.lean#L43) · [`SSEID.Params.sessionBits`](Paper/Parameters.lean#L44) · [`SSEID.Protocol.Wire.coins`](Paper/Wire.lean#L25) · [`SSEID.Protocol.Wire.transcript`](Paper/Wire.lean#L44)  
[`SSEID.Circuit.Encoding.randomBits`](Paper/SessionPacket.lean#L45)  

<a id="claim-22-circuits"></a>

### Section 22.11, circuit costs · Circuit costs for the parties and reductions

[TeX line 13005](pdf/sse-decidability-identification.tex#L13005) · [Lean statements](Statements.lean#L3564) · **Combined**

The bounds count gates with fixed encodings and polynomial-size nonuniform advice. Cost hypotheses on an interacting party describe its own transitions. The cost of the reductions is proved separately. The two equivalences active_iff and verifier_iff reduce closure under arbitrary prior wiring to gates on the separate input fields of each transition. For the framed experiment the cost assumptions can be placed on the individual operations with exact-width incoming bit vectors. The compiled verifier handles the slot index, retained header and silent steps. The verifier can be augmented to keep all rows at polynomial cost, using only the original transition bounds. All copied random bits are counted in the width.

**Theorems**  
[`SSEID.Circuit.Gets.unroll`](Paper/Unroll.lean#L45) · [`SSEID.Circuit.Easy.unroll`](Paper/Unroll.lean#L33) · [`SSEID.Circuit.enrollment`](Paper/EnrollmentCircuit.lean#L95) · [`SSEID.Circuit.Session.exchange`](Paper/ExchangeCircuit.lean#L73) · [`SSEID.Circuit.Session.honestTranscript`](Paper/HonestCircuit.lean#L46)  
[`SSEID.Circuit.checkTranscript`](Paper/HonestCircuit.lean#L74) · [`SSEID.Circuit.ReadsPlan.learn`](Paper/PlanCircuit.lean#L103) · [`SSEID.Circuit.ReadsPlan.interact`](Paper/PlanCircuit.lean#L118) · [`SSEID.Circuit.ReadsPlan.atSlot`](Paper/SlotCircuit.lean#L44) · [`SSEID.Circuit.ReadsProver.verifyFinal`](Paper/FinalCircuit.lean#L73)  
[`SSEID.Circuit.ReadsProver.extractFinal`](Paper/FinalCircuit.lean#L82) · [`SSEID.Circuit.LearningCost.cost`](Paper/Privacy.lean#L55) · [`SSEID.Circuit.Encoding.packet_layout`](Paper/WordPacketLayout.lean#L15) · [`SSEID.Circuit.Encoding.read_packet`](Paper/WordPacketLayout.lean#L33) · [`SSEID.Circuit.Encoding.decode_size`](Paper/WordPacketCircuit.lean#L14)  
[`SSEID.Circuit.Encoding.encode_size`](Paper/WordPacketCircuit.lean#L19) · [`SSEID.Circuit.Encoding.exchange_size`](Paper/SessionGates.lean#L26) · [`SSEID.Circuit.Encoding.verifier_size`](Paper/SessionGates.lean#L20) · [`SSEID.Circuit.Transitions.node_iff`](Paper/TransitionNode.lean#L28) · [`SSEID.Circuit.Transitions.plan_iff`](Paper/TransitionPlan.lean#L30)  
[`SSEID.Circuit.Transitions.prover_iff`](Paper/TransitionProver.lean#L26) · [`SSEID.Circuit.Transitions.key_gates`](Paper/TransitionKey.lean#L22) · [`SSEID.Circuit.Transitions.active_iff`](Paper/TransitionActive.lean#L28) · [`SSEID.Circuit.Transitions.verifier_iff`](Paper/TransitionPrivacy.lean#L24) · [`SSEID.Circuit.Messages.PeerGates.available_size`](Paper/MessagePeer.lean#L37)  
[`SSEID.Circuit.Messages.PeerGates.idle_size`](Paper/MessagePeer.lean#L46) · [`SSEID.Circuit.Messages.PeerGates.ask_size`](Paper/MessageRound.lean#L26) · [`SSEID.Circuit.Messages.PeerGates.deliver_size`](Paper/MessageRound.lean#L41) · [`SSEID.Circuit.Messages.PeerGates.compile`](Paper/MessagePlan.lean#L43) · [`SSEID.Circuit.Messages.ClaimantGates.compile`](Paper/MessageClaimant.lean#L56)  
[`SSEID.Circuit.Messages.verifier`](Paper/MessagePrivacy.lean#L27) · [`SSEID.Circuit.Messages.scenario`](Paper/MessageActive.lean#L27) · [`SSEID.Circuit.History.fair_narrow`](Paper/HistoryPorts.lean#L29) · [`SSEID.Circuit.History.state_narrow`](Paper/HistoryPorts.lean#L45) · [`SSEID.Circuit.History.push_gates`](Paper/HistoryAppend.lean#L20)  
[`SSEID.Circuit.History.receive_gates`](Paper/HistoryAppend.lean#L37) · [`SSEID.Circuit.History.recorded_node`](Paper/HistoryNodeSize.lean#L21) · [`SSEID.Circuit.History.recorded_plan`](Paper/HistoryNodeSize.lean#L39) · [`SSEID.Circuit.History.cost`](Paper/HistoryVerifier.lean#L26)  

**Definitions and data**  
[`SSEID.Circuit.Run`](Paper/Gates.lean#L36) · [`SSEID.Circuit.Builds`](Paper/Gates.lean#L103) · [`SSEID.Circuit.Easy`](Paper/Parallel.lean#L73) · [`SSEID.Circuit.ActiveCost`](Paper/WordCircuit.lean#L36) · [`SSEID.Circuit.Transitions.NodeGates`](Paper/TransitionNode.lean#L15)  
[`SSEID.Circuit.Transitions.PlanGates`](Paper/TransitionPlan.lean#L14) · [`SSEID.Circuit.Transitions.ProverGates`](Paper/TransitionProver.lean#L13) · [`SSEID.Circuit.Transitions.ActiveGates`](Paper/TransitionActive.lean#L17) · [`SSEID.Circuit.Transitions.VerifierGates`](Paper/TransitionPrivacy.lean#L17) · [`SSEID.Circuit.Messages.PeerGates`](Paper/MessagePeer.lean#L25)  
[`SSEID.Circuit.Messages.ClaimantGates`](Paper/MessageClaimant.lean#L18) · [`SSEID.Circuit.Messages.VerifierGates`](Paper/MessagePrivacy.lean#L19) · [`SSEID.Circuit.Messages.ScenarioGates`](Paper/MessageActive.lean#L16) · [`SSEID.Circuit.History.withHistory`](Paper/HistoryVerifier.lean#L19) · [`SSEID.Circuit.History.viewPorts`](Paper/HistoryVerifier.lean#L23)  

<a id="claim-22-main"></a>

### Section 22.11, main statements · The four principal conclusions in a single theorem

[TeX line 13049](pdf/sse-decidability-identification.tex#L13049) · [Lean statements](Statements.lean#L3620) · **Direct**

The first three conjuncts give a computable solver, uniform time and space bounds for a Boolean decision, and a lag estimate. The final conjunct is an implication from the stated security hypothesis to the identification result.

**Theorems**  
[`WilliamsSSE.Paper.main_results`](Paper/MainResults.lean#L18) · [`WilliamsSSE.strongShiftEquivalence_decidable`](SSE.lean#L8) · [`WilliamsSSE.Paper.Machine.Bit.Tapes.Language.encoded`](Paper/FormatDynamical.lean#L28) · [`WilliamsSSE.Paper.ShortLag.binary_lag`](Paper/LagBinary.lean#L18) · [`SSEID.Circuit.Encoding.result`](Paper/IdentificationResult.lean#L26)  

## Declaration names in the manuscript

Here are the names explicitly printed in the text. The line numbers link to the corresponding uses in the TeX source. The lists above include other lemmas used in the proofs.

- [`SSEID.Circuit.Encoding.bit_iff`](Paper/BitPremise.lean#L36)  [line 13029](pdf/sse-decidability-identification.tex#L13029)
- [`SSEID.Circuit.Encoding.checked_bits`](Paper/FactorCertificate.lean#L31)  [line 12132](pdf/sse-decidability-identification.tex#L12132)
- [`SSEID.Circuit.Encoding.result`](Paper/IdentificationResult.lean#L26)  [line 13040](pdf/sse-decidability-identification.tex#L13040), [line 13063](pdf/sse-decidability-identification.tex#L13063)
- [`SSEID.Circuit.HardSSE.oneWay`](Paper/PaddedCircuit.lean#L93)  [line 13030](pdf/sse-decidability-identification.tex#L13030)
- [`SSEID.Circuit.History.framed_real`](Paper/HistoryFramed.lean#L22)  [line 12988](pdf/sse-decidability-identification.tex#L12988)
- [`SSEID.Circuit.History.framed_sim`](Paper/HistoryFramed.lean#L30)  [line 12989](pdf/sse-decidability-identification.tex#L12989)
- [`SSEID.Circuit.History.framed_view`](Paper/HistoryFramed.lean#L42)  [line 12990](pdf/sse-decidability-identification.tex#L12990)
- [`SSEID.Circuit.Messages.ClaimantGates.compile`](Paper/MessageClaimant.lean#L56)  [line 12973](pdf/sse-decidability-identification.tex#L12973)
- [`SSEID.Circuit.Messages.PeerGates.compile`](Paper/MessagePlan.lean#L43)  [line 12973](pdf/sse-decidability-identification.tex#L12973)
- [`SSEID.Circuit.Messages.identification`](Paper/MessageActive.lean#L39)  [line 12975](pdf/sse-decidability-identification.tex#L12975)
- [`SSEID.Circuit.Messages.sequential`](Paper/MessagePrivacy.lean#L37)  [line 12974](pdf/sse-decidability-identification.tex#L12974)
- [`SSEID.Circuit.OneProtocol.checked_identification`](Paper/SingleIdentification.lean#L42)  [line 13042](pdf/sse-decidability-identification.tex#L13042)
- [`SSEID.Circuit.OneProtocol.same_probability`](Paper/SessionPremise.lean#L20)  [line 13047](pdf/sse-decidability-identification.tex#L13047)
- [`SSEID.Circuit.Privacy.public_simulator`](Paper/PublicPlan.lean#L42)  [line 13036](pdf/sse-decidability-identification.tex#L13036)
- [`SSEID.Circuit.Privacy.simultaneous`](Paper/PublicWorst.lean#L19)  [line 13038](pdf/sse-decidability-identification.tex#L13038)
- [`SSEID.Circuit.Transitions.active_iff`](Paper/TransitionActive.lean#L28)  [line 12971](pdf/sse-decidability-identification.tex#L12971)
- [`SSEID.Circuit.Transitions.verifier_iff`](Paper/TransitionPrivacy.lean#L24)  [line 12971](pdf/sse-decidability-identification.tex#L12971)
- [`SSEID.Hill.one_bit`](Paper/OneBit.lean#L60)  [line 13032](pdf/sse-decidability-identification.tex#L13032)
- [`SSEID.Protocol.Wire.Framed.accepted_size`](Paper/FramedRecovery.lean#L35)  [line 12920](pdf/sse-decidability-identification.tex#L12920)
- [`SSEID.Protocol.Wire.Framed.fresh_eq`](Paper/FramedAccept.lean#L36)  [line 12918](pdf/sse-decidability-identification.tex#L12918)
- [`SSEID.Protocol.Wire.Framed.once`](Paper/FramedOnce.lean#L13)  [line 12918](pdf/sse-decidability-identification.tex#L12918)
- [`SSEID.Protocol.Wire.Framed.review_image`](Paper/FramedRecovery.lean#L21)  [line 12919](pdf/sse-decidability-identification.tex#L12919)
- [`SSEID.Protocol.Wire.Framed.run_eq`](Paper/FramedLearning.lean#L17)  [line 12918](pdf/sse-decidability-identification.tex#L12918)
- [`SSEID.Protocol.Wire.Framed.simulate_eq`](Paper/FramedSimulation.lean#L22)  [line 12918](pdf/sse-decidability-identification.tex#L12918)
- [`Williams.Components.extension_criterion`](Solutions/Sol_WilliamsSSE_direct.lean#L9799)  [line 4444](pdf/sse-decidability-identification.tex#L4444)
- [`Williams.Components.prescribed_reduction`](Solutions/Sol_WilliamsSSE_direct.lean#L9771)  [line 4446](pdf/sse-decidability-identification.tex#L4446)
- [`Williams.Crossing.certificate_to_action`](Solutions/Sol_WilliamsSSE_direct.lean#L43927)  [line 4275](pdf/sse-decidability-identification.tex#L4275)
- [`Williams.Crossing.certificate_to_sse`](Solutions/Sol_WilliamsSSE_direct.lean#L42532)  [line 4274](pdf/sse-decidability-identification.tex#L4274)
- [`Williams.Crossing.certificate_to_word`](Solutions/Sol_WilliamsSSE_direct.lean#L44413)  [line 4276](pdf/sse-decidability-identification.tex#L4276)
- [`Williams.Crossing.common_certificates`](Solutions/Sol_WilliamsSSE_direct.lean#L42801)  [line 4279](pdf/sse-decidability-identification.tex#L4279)
- [`Williams.Marks.polynomial_pair`](Solutions/Sol_WilliamsSSE_direct.lean#L55894)  [line 3238](pdf/sse-decidability-identification.tex#L3238)
- [`Williams.Marks.polynomial_reduced`](Solutions/Sol_WilliamsSSE_direct.lean#L55926)  [line 3246](pdf/sse-decidability-identification.tex#L3246), [line 7520](pdf/sse-decidability-identification.tex#L7520)
- [`Williams.Marks.triangular`](Solutions/Sol_WilliamsSSE_direct.lean#L55641)  [line 3237](pdf/sse-decidability-identification.tex#L3237)
- [`Williams.PositiveDelay.ordered_iff`](Solutions/Sol_WilliamsSSE_direct.lean#L12215)  [line 4987](pdf/sse-decidability-identification.tex#L4987)
- [`Williams.PositiveDelay.word_decision`](Solutions/Sol_WilliamsSSE_direct.lean#L12777)  [line 4989](pdf/sse-decidability-identification.tex#L4989)
- [`Williams.Restriction.Truncation.vanish`](Solutions/Sol_WilliamsSSE_direct.lean#L52569)  [line 2282](pdf/sse-decidability-identification.tex#L2282)
- [`WilliamsSSE.Checks.accepts`](Solutions/Sol_WilliamsSSE_direct.lean#L15352)  [line 501](pdf/sse-decidability-identification.tex#L501)
- [`WilliamsSSE.Detection.constant`](Solutions/Sol_WilliamsSSE_direct.lean#L71792)  [line 1640](pdf/sse-decidability-identification.tex#L1640)
- [`WilliamsSSE.Paper.AffineLabels.affine_table`](Paper/AffineAlgorithm.lean#L56)  [line 6222](pdf/sse-decidability-identification.tex#L6222)
- [`WilliamsSSE.Paper.Boundary.boundary`](Paper/BoundaryHom.lean#L28)  [line 1634](pdf/sse-decidability-identification.tex#L1634)
- [`WilliamsSSE.Paper.Boundary.depth`](Paper/BoundaryHom.lean#L40)  [line 1636](pdf/sse-decidability-identification.tex#L1636)
- [`WilliamsSSE.Paper.Boundary.invariant`](Paper/BoundaryInvariant.lean#L20)  [line 1639](pdf/sse-decidability-identification.tex#L1639)
- [`WilliamsSSE.Paper.Boundary.onto`](Paper/BoundarySurjection.lean#L33)  [line 1635](pdf/sse-decidability-identification.tex#L1635)
- [`WilliamsSSE.Paper.CentralWord.calculation`](Paper/CollectResult.lean#L38)  [line 1236](pdf/sse-decidability-identification.tex#L1236)
- [`WilliamsSSE.Paper.Clearing.FilteredIso.lemma_sign`](Paper/ClearingAmbient.lean#L55)  [line 5011](pdf/sse-decidability-identification.tex#L5011)
- [`WilliamsSSE.Paper.Clearing.Rep.equal`](Paper/ClearingDirectLimit.lean#L22)  [line 5008](pdf/sse-decidability-identification.tex#L5008)
- [`WilliamsSSE.Paper.Clearing.group_iff`](Paper/ClearingDirectLimit.lean#L40)  [line 5009](pdf/sse-decidability-identification.tex#L5009)
- [`WilliamsSSE.Paper.Clearing.intrinsic_of_lag`](Paper/ClearingLinear.lean#L53)  [line 5014](pdf/sse-decidability-identification.tex#L5014)
- [`WilliamsSSE.Paper.Conjugacy.SFT.computable_lists`](Paper/SftDecision.lean#L23)  [line 466](pdf/sse-decidability-identification.tex#L466)
- [`WilliamsSSE.Paper.Conjugacy.decorated_realization`](Paper/BilateralRealization.lean#L28)  [line 802](pdf/sse-decidability-identification.tex#L802)
- [`WilliamsSSE.Paper.Conjugacy.delta_transport`](Paper/PathCharacters.lean#L37)  [line 2170](pdf/sse-decidability-identification.tex#L2170)
- [`WilliamsSSE.Paper.Conjugacy.exactEquiv`](Paper/BilateralLeast.lean#L31)  [line 801](pdf/sse-decidability-identification.tex#L801)
- [`WilliamsSSE.Paper.Conjugacy.least_period_cut`](Paper/PeriodPaths.lean#L40)  [line 708](pdf/sse-decidability-identification.tex#L708)
- [`WilliamsSSE.Paper.Conjugacy.mixing_paths`](Paper/ShortCriterion.lean#L21)  [line 813](pdf/sse-decidability-identification.tex#L813)
- [`WilliamsSSE.Paper.Conjugacy.omega_transport`](Paper/PathTransport.lean#L41)  [line 2171](pdf/sse-decidability-identification.tex#L2171)
- [`WilliamsSSE.Paper.Corner.Loop`](Paper/CornerGroup.lean#L48)  [line 11719](pdf/sse-decidability-identification.tex#L11719)
- [`WilliamsSSE.Paper.Corner.preserve_point`](Paper/CornerPreservePoint.lean#L23)  [line 11712](pdf/sse-decidability-identification.tex#L11712)
- [`WilliamsSSE.Paper.Fast.Materialize.Label.local_bits`](Paper/LocalBinaryLabel.lean#L26)  [line 11372](pdf/sse-decidability-identification.tex#L11372)
- [`WilliamsSSE.Paper.Fast.Materialize.Label.time`](Paper/LabelDomain.lean#L47)  [line 6641](pdf/sse-decidability-identification.tex#L6641)
- [`WilliamsSSE.Paper.Fast.Materialize.bit_time`](Paper/LabelDecode.lean#L45)  [line 6643](pdf/sse-decidability-identification.tex#L6643)
- [`WilliamsSSE.Paper.Fast.Polytime.on_bits`](Paper/LocalBinaryTime.lean#L39)  [line 11366](pdf/sse-decidability-identification.tex#L11366)
- [`WilliamsSSE.Paper.Fast.Reduction.Problem.computed`](Paper/TimeProblemRun.lean#L18)  [line 9541](pdf/sse-decidability-identification.tex#L9541)
- [`WilliamsSSE.Paper.Fast.Route.Packet.class_correct`](Paper/TimeReport.lean#L45)  [line 9135](pdf/sse-decidability-identification.tex#L9135)
- [`WilliamsSSE.Paper.Fast.Route.report_time`](Paper/TimeReport.lean#L61)  [line 9134](pdf/sse-decidability-identification.tex#L9134)
- [`WilliamsSSE.Paper.Fast.Route.zero_time`](Paper/TimeReport.lean#L64)  [line 9136](pdf/sse-decidability-identification.tex#L9136)
- [`WilliamsSSE.Paper.Fast.lag_local`](Paper/LocalBinaryAlgorithms.lean#L12)  [line 11369](pdf/sse-decidability-identification.tex#L11369)
- [`WilliamsSSE.Paper.Fast.lag_time`](Paper/TimeLagInput.lean#L36)  [line 9546](pdf/sse-decidability-identification.tex#L9546)
- [`WilliamsSSE.Paper.Fast.orbit_local`](Paper/LocalBinaryTest.lean#L36)  [line 11370](pdf/sse-decidability-identification.tex#L11370)
- [`WilliamsSSE.Paper.Fast.orbit_time`](Paper/TimeOrbitSize.lean#L30)  [line 9547](pdf/sse-decidability-identification.tex#L9547)
- [`WilliamsSSE.Paper.Fast.report_local`](Paper/LocalBinaryAlgorithms.lean#L20)  [line 11371](pdf/sse-decidability-identification.tex#L11371)
- [`WilliamsSSE.Paper.Fast.requested_local`](Paper/LocalBinaryAlgorithms.lean#L9)  [line 11369](pdf/sse-decidability-identification.tex#L11369)
- [`WilliamsSSE.Paper.Fast.requested_time`](Paper/TimePrescription.lean#L42)  [line 9539](pdf/sse-decidability-identification.tex#L9539)
- [`WilliamsSSE.Paper.Fast.stationary_time`](Paper/TimeLagInput.lean#L40)  [line 9545](pdf/sse-decidability-identification.tex#L9545)
- [`WilliamsSSE.Paper.Fibre.criterion`](Paper/FibreCriterion.lean#L20)  [line 1632](pdf/sse-decidability-identification.tex#L1632)
- [`WilliamsSSE.Paper.Forbidden.example_result`](Paper/ForbiddenConclusion.lean#L40)  [line 4351](pdf/sse-decidability-identification.tex#L4351)
- [`WilliamsSSE.Paper.Forward.WordValue`](Paper/ForwardVector.lean#L41)  [line 7938](pdf/sse-decidability-identification.tex#L7938)
- [`WilliamsSSE.Paper.Forward.aligned`](Paper/ForwardCompanion.lean#L40)  [line 7944](pdf/sse-decidability-identification.tex#L7944)
- [`WilliamsSSE.Paper.Forward.comparison`](Paper/ForwardDelta.lean#L34)  [line 7943](pdf/sse-decidability-identification.tex#L7943)
- [`WilliamsSSE.Paper.Forward.endpoint_word`](Paper/ForwardCompanion.lean#L31)  [line 7944](pdf/sse-decidability-identification.tex#L7944)
- [`WilliamsSSE.Paper.Forward.symbols`](Paper/ForwardDelta.lean#L14)  [line 7942](pdf/sse-decidability-identification.tex#L7942)
- [`WilliamsSSE.Paper.IntegralReduction.integer`](Paper/IntegralClear.lean#L60)  [line 1518](pdf/sse-decidability-identification.tex#L1518)
- [`WilliamsSSE.Paper.IntegralReduction.polynomial`](Paper/IntegralStable.lean#L32)  [line 1519](pdf/sse-decidability-identification.tex#L1519)
- [`WilliamsSSE.Paper.Interpolation.polynomial`](Paper/InterpolationPolynomial.lean#L60)  [line 3247](pdf/sse-decidability-identification.tex#L3247)
- [`WilliamsSSE.Paper.Interpolation.real_path`](Paper/InterpolationReal.lean#L70)  [line 3524](pdf/sse-decidability-identification.tex#L3524)
- [`WilliamsSSE.Paper.Locality.quotient`](Paper/LocalityMatched.lean#L32)  [line 2308](pdf/sse-decidability-identification.tex#L2308)
- [`WilliamsSSE.Paper.Locality.single_height`](Paper/LocalityRead.lean#L31)  [line 2308](pdf/sse-decidability-identification.tex#L2308)
- [`WilliamsSSE.Paper.Machine.Bit.BoundedRun.primitive_decision`](Paper/BoundedDecider.lean#L31)  [line 5593](pdf/sse-decidability-identification.tex#L5593)
- [`WilliamsSSE.Paper.Machine.Bit.Explicit.sse`](Paper/ExplicitRun.lean#L32)  [line 11293](pdf/sse-decidability-identification.tex#L11293)
- [`WilliamsSSE.Paper.Machine.Bit.Explicit.tape_timing`](Paper/TapeTiming.lean#L12)  [line 11342](pdf/sse-decidability-identification.tex#L11342)
- [`WilliamsSSE.Paper.Machine.Bit.Tapes.Language.both_languages`](Paper/FormatDynamical.lean#L20)  [line 11413](pdf/sse-decidability-identification.tex#L11413)
- [`WilliamsSSE.Paper.Machine.Bit.Tapes.Language.encoded`](Paper/FormatDynamical.lean#L28)  [line 13061](pdf/sse-decidability-identification.tex#L13061)
- [`WilliamsSSE.Paper.Machine.Bit.Tapes.Path.configurations`](Paper/HeadCardinal.lean#L13)  [line 11352](pdf/sse-decidability-identification.tex#L11352)
- [`WilliamsSSE.Paper.Machine.Bit.Tapes.simulation`](Paper/HeadStart.lean#L29)  [line 11341](pdf/sse-decidability-identification.tex#L11341)
- [`WilliamsSSE.Paper.Machine.Bit.sse_machine`](Paper/StackDecision.lean#L34)  [line 520](pdf/sse-decidability-identification.tex#L520), [line 11237](pdf/sse-decidability-identification.tex#L11237)
- [`WilliamsSSE.Paper.Machine.deliver`](Paper/DeliveryFiltered.lean#L38)  [line 11178](pdf/sse-decidability-identification.tex#L11178)
- [`WilliamsSSE.Paper.Machine.recurrent_test`](Paper/CheckRecurrent.lean#L17)  [line 11179](pdf/sse-decidability-identification.tex#L11179)
- [`WilliamsSSE.Paper.Named.columns`](Paper/NamedColumns.lean#L18)  [line 5669](pdf/sse-decidability-identification.tex#L5669)
- [`WilliamsSSE.Paper.Named.variableAction`](Paper/NamedChoice.lean#L17)  [line 5670](pdf/sse-decidability-identification.tex#L5670)
- [`WilliamsSSE.Paper.PeriodEstimate.leastCut`](Paper/PeriodMinimum.lean#L70)  [line 707](pdf/sse-decidability-identification.tex#L707)
- [`WilliamsSSE.Paper.PeriodEstimate.orbits`](Paper/PeriodMinimum.lean#L39)  [line 707](pdf/sse-decidability-identification.tex#L707)
- [`WilliamsSSE.Paper.PhaseColor.real_bound`](Paper/PhaseBounded.lean#L29)  [line 11710](pdf/sse-decidability-identification.tex#L11710)
- [`WilliamsSSE.Paper.PhaseOrder.short_test`](Paper/PhaseShort.lean#L23)  [line 10524](pdf/sse-decidability-identification.tex#L10524)
- [`WilliamsSSE.Paper.PresentationArrow.Arrow.iff_columns`](Paper/ArrowGenerators.lean#L40)  [line 1464](pdf/sse-decidability-identification.tex#L1464)
- [`WilliamsSSE.Paper.PresentationArrow.Arrow.unique`](Paper/ArrowUnique.lean#L26)  [line 1466](pdf/sse-decidability-identification.tex#L1466)
- [`WilliamsSSE.Paper.Primitive.large`](Paper/PrimitiveCut.lean#L15)  [line 700](pdf/sse-decidability-identification.tex#L700)
- [`WilliamsSSE.Paper.Recognize.existsAt`](Paper/OracleComplete.lean#L33)  [line 514](pdf/sse-decidability-identification.tex#L514)
- [`WilliamsSSE.Paper.Recognize.solve`](Paper/OracleSolver.lean#L32)  [line 510](pdf/sse-decidability-identification.tex#L510)
- [`WilliamsSSE.Paper.SelfAction.compute`](Paper/SelfReport.lean#L37)  [line 6202](pdf/sse-decidability-identification.tex#L6202)
- [`WilliamsSSE.Paper.SelfAction.orbit_count`](Paper/SelfOrbits.lean#L45)  [line 6203](pdf/sse-decidability-identification.tex#L6203)
- [`WilliamsSSE.Paper.ShortEdges.PrivateGraph.common`](Paper/ShortComparison.lean#L29)  [line 2306](pdf/sse-decidability-identification.tex#L2306)
- [`WilliamsSSE.Paper.ShortLag.Numerics.covers`](Paper/LagWorksheet.lean#L275)  [line 12052](pdf/sse-decidability-identification.tex#L12052)
- [`WilliamsSSE.Paper.ShortLag.Numerics.display`](Paper/LagDisplayTotal.lean#L192)  [line 12049](pdf/sse-decidability-identification.tex#L12049)
- [`WilliamsSSE.Paper.ShortLag.Numerics.display_bound`](Paper/LagDisplayTotal.lean#L196)  [line 12051](pdf/sse-decidability-identification.tex#L12051)
- [`WilliamsSSE.Paper.ShortLag.binary_lag`](Paper/LagBinary.lean#L18)  [line 12054](pdf/sse-decidability-identification.tex#L12054), [line 13062](pdf/sse-decidability-identification.tex#L13062)
- [`WilliamsSSE.Paper.ShortLag.shift`](Paper/LagTests.lean#L20)  [line 12083](pdf/sse-decidability-identification.tex#L12083)
- [`WilliamsSSE.Paper.ShortLag.single`](Paper/LagTests.lean#L33)  [line 12084](pdf/sse-decidability-identification.tex#L12084)
- [`WilliamsSSE.Paper.ShortLag.strong`](Paper/LagTests.lean#L29)  [line 12083](pdf/sse-decidability-identification.tex#L12083)
- [`WilliamsSSE.Paper.SplitIndex.introduction`](Paper/IndexPerron.lean#L29)  [line 6243](pdf/sse-decidability-identification.tex#L6243)
- [`WilliamsSSE.Paper.SplitIndex.missingProduct`](Paper/IndexComputed.lean#L20)  [line 6244](pdf/sse-decidability-identification.tex#L6244)
- [`WilliamsSSE.Paper.Stationary.StationaryIso.multiplicity`](Paper/RationalSpectrum.lean#L44)  [line 580](pdf/sse-decidability-identification.tex#L580)
- [`WilliamsSSE.Paper.Stationary.polynomial_iff`](Paper/StationaryLinear.lean#L38)  [line 554](pdf/sse-decidability-identification.tex#L554)
- [`WilliamsSSE.Paper.Stationary.presentationEquiv`](Paper/StationaryPresentation.lean#L29)  [line 553](pdf/sse-decidability-identification.tex#L553)
- [`WilliamsSSE.Paper.Stationary.primitive_sign`](Paper/ConeSign.lean#L41)  [line 634](pdf/sse-decidability-identification.tex#L634)
- [`WilliamsSSE.Paper.Stationary.rationalEquiv`](Paper/RationalSpan.lean#L33)  [line 571](pdf/sse-decidability-identification.tex#L571)
- [`WilliamsSSE.Paper.Stationary.rational_time`](Paper/RationalSpan.lean#L42)  [line 571](pdf/sse-decidability-identification.tex#L571)
- [`WilliamsSSE.Paper.Strip.productsAt`](Paper/Semilinear.lean#L16)  [line 515](pdf/sse-decidability-identification.tex#L515)
- [`WilliamsSSE.Paper.Transfer.transfer`](Paper/TransferExact.lean#L17)  [line 1637](pdf/sse-decidability-identification.tex#L1637)
- [`WilliamsSSE.Paper.Words.Delay.shortestFor`](Paper/WordMinimum.lean#L29)  [line 516](pdf/sse-decidability-identification.tex#L516)
- [`WilliamsSSE.Paper.Words.checked_solver`](Paper/ProductsChecked.lean#L46)  [line 503](pdf/sse-decidability-identification.tex#L503)
- [`WilliamsSSE.Paper.Words.shortest`](Paper/WordShortest.lean#L29)  [line 516](pdf/sse-decidability-identification.tex#L516)
- [`WilliamsSSE.Paper.main_results`](Paper/MainResults.lean#L18)  [line 13050](pdf/sse-decidability-identification.tex#L13050)
- [`WilliamsSSE.strongShiftEquivalence_decidable`](SSE.lean#L8)  [line 494](pdf/sse-decidability-identification.tex#L494), [line 13060](pdf/sse-decidability-identification.tex#L13060)
