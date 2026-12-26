# Reading and checking the Lean proofs

[Repository overview](README.md) · [Statement index](docs/STATEMENTS.md) · [Verification record](VERIFICATION.md)

This project accompanies the [manuscript](pdf/sse-decidability-identification.tex).
Open [the proof guide](ProofGuide.html) in a local browser for a searchable
index of the statements, equations, Lean types, and source extracts. It
runs offline. The page links use the adjacent PDF and source files.
The [concordance](Concordance.md) follows the paper from Section 1 through Section 22.
It links the printed claims to their Lean declarations and records the choices of
orientation, encoding and hypotheses. The [equation index](Formulas.md) maps numbered displays to their definitions and proofs.
The [statement file](Statements.lean) lists
those declarations in manuscript order. Lean checks the terms of the formal
theorems. Comparison of a theorem with the prose is a separate mathematical task.

## Starting points

| Read this file | For this question |
| --- | --- |
| [Paper/SingleIdentification.lean](Paper/SingleIdentification.lean) | What follows for the same generator, with the premise and success event both expressed using the matrix checker? |
| [Paper/SessionWordCheck.lean](Paper/SessionWordCheck.lean) and [Paper/SessionWordBound.lean](Paper/SessionWordBound.lean) | Does the extraction inequality use exactly the checked certificate relation? |
| [Paper/MainResults.lean](Paper/MainResults.lean) | What are the decision, complexity, lag and identification conclusions? |
| [Definitions/Def_WilliamsSSE_Matrices.lean](Definitions/Def_WilliamsSSE_Matrices.lean) and [Definitions/Def_WilliamsSSE_Words.lean](Definitions/Def_WilliamsSSE_Words.lean) | Which matrices, paths, inputs and returned words are meant? |
| [SSE.lean](SSE.lean) | What does the computable solver guarantee? |
| [Paper/ProductsChecked.lean](Paper/ProductsChecked.lean) | How does the primitive recursive checker relate to the products of a returned word? |
| [Paper/ArrowGenerators.lean](Paper/ArrowGenerators.lean) and [Paper/ArrowUnique.lean](Paper/ArrowUnique.lean) | Which polynomial lifts induce the same map of cokernels, and why do their charges agree? |
| [Paper/CycleAtLevel.lean](Paper/CycleAtLevel.lean) and [Paper/CycleComparisons.lean](Paper/CycleComparisons.lean) | Which lifts give the rotation and exchange formulas at the stated level? |
| [Paper/BlockRecoding.lean](Paper/BlockRecoding.lean) and [Paper/BlockInvariance.lean](Paper/BlockInvariance.lean) | Why are the relative classes independent of the two word lengths? |
| [Paper/NormalJoint.lean](Paper/NormalJoint.lean) and [Paper/NormalIndependent.lean](Paper/NormalIndependent.lean) | How do both normalized graphs retain the requested phases and uniform estimates? |
| [Paper/PrivateAll.lean](Paper/PrivateAll.lean) and [Paper/PrivateRestrict.lean](Paper/PrivateRestrict.lean) | How do the incidence products restrict to the paths on the common short edges? |
| [Paper/ShortComparison.lean](Paper/ShortComparison.lean) | How do the short-edge matching and the charge calculation give the same comparison? |
| [Paper/SeriesBanach.lean](Paper/SeriesBanach.lean), [Paper/SeriesDisk.lean](Paper/SeriesDisk.lean) and [Paper/NormalFull.lean](Paper/NormalFull.lean) | How do finite truncations give bounds in the series algebra and analyticity on the required disk? |
| [Paper/BilateralWilliams.lean](Paper/BilateralWilliams.lean) and [Paper/BilateralDecision.lean](Paper/BilateralDecision.lean) | Why does the decision also apply to topological conjugacy of two-sided edge shifts? |
| [Paper/SftDecision.lean](Paper/SftDecision.lean) | How are lists of forbidden words converted into matrix inputs? |
| [Paper/BilateralLeast.lean](Paper/BilateralLeast.lean) and [Paper/BilateralRealization.lean](Paper/BilateralRealization.lean) | How do the finite periodic records and their images agree with actual two-sided paths? |
| [Paper/StationaryPresentation.lean](Paper/StationaryPresentation.lean) and [Paper/StationaryLinear.lean](Paper/StationaryLinear.lean) | Why does the direct limit have the claimed polynomial presentation and the same stationary maps? |
| [Paper/RationalSpan.lean](Paper/RationalSpan.lean) and [Paper/ConeSign.lean](Paper/ConeSign.lean) | Which rational space and order cone does the direct limit carry? |
| [Paper/PeriodError.lean](Paper/PeriodError.lean), [Paper/PeriodCutoff.lean](Paper/PeriodCutoff.lean) and [Paper/PeriodMinimum.lean](Paper/PeriodMinimum.lean) | How large is the orbit count error and how can we compute the least admissible cutoff? |
| [Paper/ShortCriterion.lean](Paper/ShortCriterion.lean) and [Paper/ShortImage.lean](Paper/ShortImage.lean) | Does the mixing criterion allow a prescribed bijection of the actual periodic paths? |
| [Paper/ChartExpansion.lean](Paper/ChartExpansion.lean) and [Paper/ChartFinite.lean](Paper/ChartFinite.lean) | How do rectangular polynomial blocks give the three tail identities and how does a cut recover every return coefficient? |
| [Paper/TraceIdeal.lean](Paper/TraceIdeal.lean), [Paper/TraceDiscard.lean](Paper/TraceDiscard.lean) and [Paper/TraceArray.lean](Paper/TraceArray.lean) | Why does the regular trace matrix compute the Jacobson radical used in the rational quotient? |
| [Paper/IndexPerron.lean](Paper/IndexPerron.lean) and [Paper/IndexDivisor.lean](Paper/IndexDivisor.lean) | Why does the class count divide the product of all missing least periods greater than one? |
| [Paper/IntegralStable.lean](Paper/IntegralStable.lean) and [Paper/CollectResult.lean](Paper/CollectResult.lean) | How are determinant-one polynomial matrices lifted and central words evaluated in Section 3? |
| [Paper/BlockTransient.lean](Paper/BlockTransient.lean) and [Paper/BlockFactors.lean](Paper/BlockFactors.lean) | Which forward and reverse matrices implement the block cuts? |
| [Paper/ReturnAffine.lean](Paper/ReturnAffine.lean) and [Paper/GyrationCoordinates.lean](Paper/GyrationCoordinates.lean) | How do the return labels compose, and how are signs and rotations added? |
| [Paper/OrbitPolynomialBound.lean](Paper/OrbitPolynomialBound.lean) and [Paper/OrbitRatioBound.lean](Paper/OrbitRatioBound.lean) | How are polynomial values, determinants and nonzero ratios bounded without rounding a root? |
| [Paper/LocalBinaryAlgorithms.lean](Paper/LocalBinaryAlgorithms.lean) and [Paper/LocalBinaryLabel.lean](Paper/LocalBinaryLabel.lean) | How much time does the local simulation take, and how are all the output digits recovered? |
| [Paper/PerronResolvent.lean](Paper/PerronResolvent.lean) | How is the Perron comparison converted to an integer test? |
| [Paper/CharacterOutput.lean](Paper/CharacterOutput.lean) and [Paper/CharacterClass.lean](Paper/CharacterClass.lean) | How is the signed character computed from a stationary map? |
| [Paper/CharacterCutoff.lean](Paper/CharacterCutoff.lean) and [Paper/CharacterPrescribed.lean](Paper/CharacterPrescribed.lean) | What computable tests handle unmarked and prescribed realization? |
| [Paper/HeadDecision.lean](Paper/HeadDecision.lean) | Which time and space bounds hold for a single finite-control machine? |
| [Paper/HeadCardinal.lean](Paper/HeadCardinal.lean) and [Paper/TapeTiming.lean](Paper/TapeTiming.lean) | How are distinct tape configurations counted and the cost of reading the input included? |
| [Paper/FormatTotal.lean](Paper/FormatTotal.lean) and [Paper/FormatDynamical.lean](Paper/FormatDynamical.lean) | Which binary strings are accepted? How are malformed inputs handled? |
| [Paper/BoundedDecider.lean](Paper/BoundedDecider.lean) | How can a primitive recursive iteration of the machine decide a pair of matrix codes? |
| [Paper/BoundedParse.lean](Paper/BoundedParse.lean) and [Paper/BoundedAgreement.lean](Paper/BoundedAgreement.lean) | How does one primitive recursive decoder and test on strings agree with the tape machine, including malformed data? |
| [Paper/BinaryCheckerParse.lean](Paper/BinaryCheckerParse.lean) and [Paper/BinaryCheckerPrimitive.lean](Paper/BinaryCheckerPrimitive.lean) | Can we check a proposed word directly on the bit string? |
| [Paper/LagBinary.lean](Paper/LagBinary.lean) and [Paper/LagWorksheet.lean](Paper/LagWorksheet.lean) | Which lag is bounded, and how are the exponent and coefficient checked? |
| [Paper/LagDisplayTotal.lean](Paper/LagDisplayTotal.lean) and [Paper/LagCostTime.lean](Paper/LagCostTime.lean) | How do the formulas in Section 21.9 bound the costs before rounding them to monomials? |
| [Paper/PhaseBounded.lean](Paper/PhaseBounded.lean) | Which common delay works for all the permitted nonnegative real combinations? |
| [Paper/CornerPreservePoint.lean](Paper/CornerPreservePoint.lean) | How does the integral factorization respect the distinguished vector and its inverse condition? |
| [Paper/EnrollmentAll.lean](Paper/EnrollmentAll.lean) | Why are both generated public matrices strictly positive for every seed? |
| [Paper/FactorCertificate.lean](Paper/FactorCertificate.lean) | Does the identification relation check precisely the same word as the original certificate checker? |
| [Paper/FramedOnce.lean](Paper/FramedOnce.lean) and [Paper/FramedEarly.lean](Paper/FramedEarly.lean) | What happens on a repeated challenge, or when the first message fails the sum test? |
| [Paper/FramedRecovery.lean](Paper/FramedRecovery.lean) and [Paper/FramedChannel.lean](Paper/FramedChannel.lean) | Why does a complete accepted stream have a unique decoding, and what stream do the honest parties produce? |
| [Paper/FramedBoundary.lean](Paper/FramedBoundary.lean) and [Paper/FramedSimulation.lean](Paper/FramedSimulation.lean) | How are aborts, retries and session boundaries handled on a fixed tape? |
| [Paper/HistoryPublic.lean](Paper/HistoryPublic.lean) and [Paper/HistoryFramed.lean](Paper/HistoryFramed.lean) | Why can the test see the initial random tape and all the messages, even when the verifier discards them? |
| [Paper/HistoryRead.lean](Paper/HistoryRead.lean) and [Paper/HistoryNodeSize.lean](Paper/HistoryNodeSize.lean) | How are records replayed from the incoming messages, and what do the additional gates do? |
| [Paper/MessagePrivacy.lean](Paper/MessagePrivacy.lean) and [Paper/MessageActive.lean](Paper/MessageActive.lean) | How do circuits acting on individual strings give privacy and active security? |
| [Paper/MessagePlan.lean](Paper/MessagePlan.lean) and [Paper/MessageClaimant.lean](Paper/MessageClaimant.lean) | How are headers, replies, and invalid requests handled by the circuits? |
| [Paper/TransitionActive.lean](Paper/TransitionActive.lean) and [Paper/TransitionPrivacy.lean](Paper/TransitionPrivacy.lean) | Why do gate bounds on the party’s own operations suffice? |
| [Paper/FramedPrivacy.lean](Paper/FramedPrivacy.lean) and [Paper/FramedActive.lean](Paper/FramedActive.lean) | Which privacy and impersonation bounds apply to the interaction on individual messages? |
| [Paper/IdentificationResult.lean](Paper/IdentificationResult.lean) and [Paper/PublicPrivacy.lean](Paper/PublicPrivacy.lean) | Which security hypothesis, simulators and quantifiers are used? |

To use a declaration from another Lean file, import `Paper` and refer to its
fully qualified name. Importing `SSE` alone suffices for the original decision
theorem. For example,

```lean
import Paper

#check WilliamsSSE.strongShiftEquivalence_decidable
#check WilliamsSSE.Paper.Words.checked_solver
#check WilliamsSSE.Paper.Conjugacy.classification
#check WilliamsSSE.Paper.Machine.Bit.Tapes.sse
#check WilliamsSSE.Paper.Machine.Bit.Tapes.Language.both_languages
#check WilliamsSSE.Paper.ShortLag.binary_lag
#check SSEID.Circuit.Encoding.result
#print axioms WilliamsSSE.Paper.main_results
```

## What to infer from the statements

* Matrices can have different orders, including zero. Decoding a pair consisting
  of an order and a list of natural numbers uses row-major order and fills
  missing positions with zeros. A word records each new order and the two
  factor lists. The empty word requires equal endpoints.
* The decision theorem gives a computable function with a certificate on
  every positive instance. The time bound in Section 21 concerns the Boolean
  decision. The fixed machine may have a very large finite control. Its
  step bounds measure runs on the specified encoding. The numerical lag
  is a bound for shift equivalences, with an additional realization condition
  on the forward map in the strong case. It supplies no bound on the length
  of the shortest strong word in Baker's family.
* The identification result has a premise about the exact distribution of
  public pairs and the prescribed witness relation. It quantifies over
  polynomial-size nonuniform circuit families and permits sequential
  learning with retained state. The premise remains an assumption. No
  security premise is used in the matrix decision or its time and space
  bounds. The formal protocol is a mathematical specification.
* The combined decision proof in
  [Solutions/Sol_WilliamsSSE_direct.lean](Solutions/Sol_WilliamsSSE_direct.lean)
  differs from the earlier standalone version only in the qualification
  `open _root_.Williams.Restriction.Windows` in place of `open Windows`.
  This resolves a namespace warning. The input definitions and decision statement are unchanged.

## Checking a word against bits

The executable functions `bits`, `parse` and `check` are in
`WilliamsSSE.Paper.Machine.Bit.BinaryChecker`. A bit list starts with
the high bit. Writing a matrix pair uses the same zero padding and
row-major order as `decode`. Reading it returns canonical lists of exactly
the indicated dimensions. The parser rejects an order whose square
exceeds the total bit count before allocating its entry list. It checks
the end marker and re-encodes all fields, including the length.

```lean
import Paper.BinaryCheckerPrimitive
open WilliamsSSE.Paper.Machine.Bit
open BinaryChecker

#eval bits ((1,[2]),(2,[1,1,1,1]))
#eval parse (Tapes.stream 31904582960)
#eval check (Tapes.stream 31904582960) [(2,[1,1],[1,1])]
#check check_iff
#check verified_language
```

The input is the 35-bit string `11101101101101010010100110100110000`.
The word is a single step. Its first rectangle is a row of two ones and
the second is a column of two ones. The products are the one-by-one matrix
with entry two and the two-by-two matrix of ones. The last evaluation
returns `true`. A `false` result rejects only the proposed certificate.
The theorem `verified_language` identifies the existence of an accepted
certificate with acceptance by the bounded decision machine and with
conjugacy of the encoded edge shifts.

## Reproducing the checks

Run from this folder with Lean **4.33.1**. The toolchain file and Lake
manifest pin Mathlib to `0df444a360eaa60ab8c11dca51a86af692955474`
and record the other package revisions. Keep the manifest. For a new
checkout with Elan installed, materialize the dependencies and their
Mathlib cache with `lake exe cache get`.

For a machine with limited memory, the optional Python 3.10+ driver uses
only the standard library. It verifies that every project module is
reachable from `Paper`, orders the modules into dependency chains,
and invokes Lake for one chain at a time. It sets `LEAN_NUM_THREADS=1`.
A clean build can take several hours. The driver also checks for changes
to the local Lean sources during the run.

```text
python verify.py --plan
python verify.py
```

To require the existing build to be current and repeat only the checks,
use `python verify.py --check-built`. A local package directory override
can be passed with `--packages PATH`. Check the revisions before using
an override. To run the equivalent checks directly with Lake, use

```text
lake --no-cache --wfail build SSE SSEID Binding Paper
lake --no-cache --wfail --no-build build SSE SSEID Binding Paper
lake env lean -DwarningAsError=true --run ReplayManuscript.lean
lake env lean -DwarningAsError=true --run TraceResult.lean
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true CertificateExamples.lean
lake env lean -DwarningAsError=true PeriodExamples.lean
lake env lean -DwarningAsError=true GeneratorExamples.lean
lake env lean -DwarningAsError=true TraceExamples.lean
lake env lean -DwarningAsError=true VerifyManuscript.lean
lake env lean -DwarningAsError=true Statements.lean
```

[ReplayManuscript.lean](ReplayManuscript.lean) loads an environment
containing only the external dependencies and asks Lean's kernel to
replay the project's compiled declarations in dependency order. It rejects
local axioms and checks the presence and original types of all theorem
constants. Lean can generate the same equation theorem in two modules.
The checker also replays each subsequent proof under a fresh name. It
checks that the only excluded declarations are partial `_unsafe_rec`
helpers, that each has a checked parent, and that no checked project
declaration refers to an excluded helper. This is a second pass through
Lean's own kernel.
[VerifyManuscript.lean](VerifyManuscript.lean) traverses transitive
dependencies of every project declaration, including generated auxiliaries.
The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
Explicit hypotheses are visible in theorem types, so they also require
reading the statements. [Audit.lean](Audit.lean) checks the original solver.
[CertificateExamples.lean](CertificateExamples.lean) runs ten checks on
short proposed words using `WilliamsSSE.Checks.accepts`. For example,
the factors `[1,1]` and `[1,1]`, read as a row and a column, give a step
from the one-by-one matrix with entry two to the two-by-two matrix of
ones. The file also covers rejection and order zero. Seventeen additional checks
exercise binary conversion, validation of a supplied word, a wrong total length,
an extra field, truncation and an oversized dimension.
[PeriodExamples.lean](PeriodExamples.lean) runs nine examples of the
least-period calculation, including a graph with closed paths of length
six and no orbit of least period six.
[GeneratorExamples.lean](GeneratorExamples.lean) exercises eight examples
of the row-completion procedure from Section 20.
[TraceExamples.lean](TraceExamples.lean) tests the trace pairing eight times
on the dual numbers, the algebra of two-by-two rational matrices and the
zero-dimensional algebra. In particular the upper off-diagonal matrix unit
squares to zero, yet fails the radical membership test for the matrix algebra.

## Reading the statements

The [proof guide](ProofGuide.html) contains the printed text for all 77
numbered statements and 97 numbered equations. An additional 87 entries
locate supporting arguments and definitions. Use a number like `21.1`
to find a theorem and an equation with this number. Parentheses as in
`(21.1)` select just the equation. Exact Lean names distinguish
capitalization, for example `Normalization.Paired` and
`Normalization.paired` after the full `WilliamsSSE.Paper.` prefix.

The types are taken from the checked output of [Statements.lean](Statements.lean).
The source spans are the ranges recorded by Lean. Direct references within
the index are linked in both directions. Use the complete module for
surrounding notation and variables. To recompute the kernel check from
an empty environment, including imported declarations, run the additional
command `lake env leanchecker --fresh --verbose Paper`.

## Following a proof

[TraceResult.lean](TraceResult.lean) reads the compiled project and counts
local declarations reachable from selected results. With a single fully
qualified name it lists the closure. With two names it prints a shortest
path of references from the first to the second. For example,

```text
lake env lean --run TraceResult.lean WilliamsSSE.Paper.Conjugacy.fixed_orbits WilliamsSSE.Paper.Conjugacy.fixed_count
```

The example follows the orbit-counting proof to the fixed-point count.
The references come from the types and values of declarations. The counts
include the root, generated constants and private names. They exclude
external libraries. Different proofs can share many dependencies, so these
counts do not add up to the size of the library. A declaration present in
more than one module is assigned to the first such module in the traversal.
The program uses the union of local references from all occurrences of
that name. To inspect all direct project references, use

```text
lake env lean --run TraceResult.lean --edges
```

The tab-separated fields give the fully qualified name, project module,
kind of declaration, and the list of local references. Each name occurs
once, including generated helpers.
