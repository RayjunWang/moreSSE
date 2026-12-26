# Verification of the SSE manuscript

The baseline checks of 25 December 2026 cover the [TeX source](pdf/sse-decidability-identification.tex),
its [PDF](pdf/sse-decidability-identification.pdf) and the [Lean project](README.md).
The offline [proof guide](ProofGuide.html) puts the printed
results next to the corresponding Lean statements and proof sources.
The [concordance](Concordance.md) lists the formal results.
The [equation index](Formulas.md) covers each numbered display.

## Edition

The title, abstract, proofs and bibliography are in one ASCII source file.
[The author field](pdf/sse-decidability-identification.tex#L71) and
[the AI declaration in Section 1](pdf/sse-decidability-identification.tex#L527)
are empty in this edition. The declaration heading
appears once its text is filled. The paper leaves the account of authorship
and submission chronology to the author.

The PDF was compiled with Tectonic. The [arXiv notes on TeX processing](https://info.arxiv.org/help/faq/texlive.html)
list XeLaTeX as a processor option. The checks recorded here are local.
No arXiv compilation or submission was performed.

## Mathematical scope

* **Theorem 1.1** supplies a computable function that returns a valid list of rectangular factors on every positive instance. Its input permits different orders and order zero.
* **Theorem 21.1** bounds space and time for a Boolean decision. The bound counts input loading and local work-tape moves. The control may include a large fixed table for short inputs. The remark addresses the running-time alternative of Note 181, Problem 4.1. The growth of the minimum number of elementary steps in Baker's family remains separate.
* **Theorem 21.2** bounds the lag of a shift equivalence. In the strong case there is an additional condition on the forward product up to delay. This estimate concerns a different quantity from the shortest strong word.
* **Theorem 22.1** is conditional on `SSEID.Circuit.Encoding.BitHypothesis`, with the precise key distribution and bounded witness relation. The proof is in a nonuniform Boolean circuit model for sequential sessions. The theorem does not establish the premise or give a deployment recommendation.

## Formal checks

| Check | Outcome |
| --- | --- |
| Lean | `leanprover/lean4:v4.33.1` |
| Mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Dependencies | 9 revisions matched the manifest. No changes to Lean sources or build files detected in the package checkouts. |
| Compiled project | 2,936 modules and 259,846 lines of source |
| Loaded entries | 49,178 constants and 32,933 theorem entries, including generated declarations and repeats |
| Kernel replay | 32,910 distinct theorem names. A further check replayed 27 proofs under fresh names (23 repeated entries in the project and 4 names also present in its dependencies). |
| Exclusions | 158 generated partial `_unsafe_rec` helpers. No reference to any of them from a replayed project declaration. |
| Project graph | 49,155 distinct names and 312,037 references between them, with the 18 closure counts below checked twice |
| Toolchain replay | `leanchecker --fresh --verbose Paper` passed from an empty environment, including imported dependencies |
| Transitive axiom check | Only `propext`, `Classical.choice` and `Quot.sound` permitted |
| Source checks | No proof placeholders or local axiom declarations detected |
| Concordance | 164 entries including 77 numbered statements, 3,326 distinct Lean names checked |
| Equation index | 97 numbered equations and 332 distinct Lean declarations |
| Source navigation | 3,756 declaration links matched to compiled source positions, 164 statement groups and 77 theorem-page links checked |
| Executable examples | 52 successful checks across certificates, binary inputs, least periods, row completion and trace pairing |

The clean build used the pinned package checkouts and one Lean thread.
The library was compiled from source in an empty project build directory.
The Lean library sources, toolchain and dependency manifest in this package
are byte-for-byte identical to those used for this baseline.
The project replay started with only the external dependencies. The separate
`leanchecker --fresh` run started with an empty environment. Both use Lean's
own kernel. Neither provides an independent implementation of the kernel. For the namespace qualification in the older standalone solver, see the [proof guide](GUIDE.md).

The executable [binary certificate checker](Paper/BinaryCheckerProof.lean)
takes a list of bits and a proposed word. Its [machine theorem](Paper/BinaryCheckerPrimitive.lean)
links existence of a valid certificate to acceptance and to conjugacy.
The [framed simulation](Paper/FramedSimulation.lean) agrees
on every fixed tape with the simulation in the statement of the security
theorem. The [privacy](Paper/FramedPrivacy.lean)
and [active identification](Paper/FramedActive.lean)
results retain the stated circuit costs and security premise.
[Verifier compilation](Paper/MessagePlan.lean) and
[claimant compilation](Paper/MessageClaimant.lean)
account for gates on individual binary fields. The corresponding statements
are [sequential privacy](Paper/MessagePrivacy.lean) and
[active identification](Paper/MessageActive.lean).
The [full view](Paper/HistoryFramed.lean) includes the tape
and one record for each slot. The [replay](Paper/HistoryRead.lean)
recovers those records and the final state from the initial state and incoming
messages. These replay equalities hold on each fixed tape independently of the security assumption.

[SingleIdentification.lean](Paper/SingleIdentification.lean) combines
the full view, the message experiments and the additive extraction inequality
for a single generator family. The enrollment premise and the success event
use the original matrix checker on the prescribed fixed-width encoding.
Uniqueness of the encoding applies to a given answer, with no assertion of
uniqueness of the word joining its endpoints.

All 77 numbered statements have a direct declaration or a family
of declarations in the concordance. Theorem 22.1 is stated with its explicit
distributional premise. The supporting arguments include 20
entries that assemble several formal steps.

The Lean checks prove the statements as typed, with their displayed hypotheses.
The association of those statements to the paper is a mathematical comparison
by the writer. Lean does not parse mathematical English, verify historical
claims, certify references or prove the security assumption.

## Following the main proofs

[TraceResult.lean](TraceResult.lean) follows the constants
mentioned in the types and values of each root. A name present more than once
is assigned to its first module, using the union of local references from its
occurrences. The counts include the root
and generated declarations from this project. The last column counts reachable
names beginning with the public namespace `SSEID`. The closures overlap.
External dependencies are outside the count.

The four theorem names in the table on page 180 are direct references of
`main_results`. The graph also confirms paths from `checked_identification`
to the premise equivalence, the full-view theorem, the active experiment,
the finite extraction inequality and the certificate checker equivalence.

| Root | Modules | Constants | Theorem constants | SSEID names |
| --- | ---: | ---: | ---: | ---: |
| `WilliamsSSE.strongShiftEquivalence_decidable` | 4 | 9,863 | 7,651 | 0 |
| `WilliamsSSE.Paper.Conjugacy.classification` | 27 | 175 | 116 | 0 |
| `WilliamsSSE.Paper.Conjugacy.SFT.computable_lists` | 38 | 10,106 | 7,822 | 0 |
| `WilliamsSSE.Paper.Conjugacy.mixing_paths` | 96 | 8,192 | 6,402 | 0 |
| `WilliamsSSE.Paper.Conjugacy.least_period_cut` | 13 | 232 | 164 | 0 |
| `WilliamsSSE.Paper.PeriodEstimate.orbit_estimate` | 14 | 200 | 146 | 0 |
| `WilliamsSSE.Paper.Machine.Bit.Tapes.Language.encoded` | 577 | 13,173 | 9,992 | 0 |
| `WilliamsSSE.Paper.ShortLag.binary_lag` | 360 | 11,387 | 8,848 | 0 |
| `WilliamsSSE.Paper.Machine.Bit.BinaryChecker.verified_language` | 630 | 14,568 | 10,923 | 0 |
| `SSEID.Circuit.Encoding.result` | 130 | 2,076 | 1,311 | 2,013 |
| `SSEID.Protocol.Wire.Framed.privacy` | 52 | 355 | 60 | 354 |
| `SSEID.Protocol.Wire.Framed.framed_identification` | 144 | 2,196 | 1,338 | 2,133 |
| `SSEID.Circuit.Messages.sequential` | 73 | 615 | 291 | 607 |
| `SSEID.Circuit.Messages.identification` | 159 | 2,292 | 1,407 | 2,228 |
| `SSEID.Circuit.History.framed_view` | 93 | 947 | 456 | 917 |
| `SSEID.Circuit.OneProtocol.certificate_gap` | 32 | 402 | 191 | 341 |
| `SSEID.Circuit.OneProtocol.checked_identification` | 182 | 2,429 | 1,483 | 2,334 |
| `WilliamsSSE.Paper.main_results` | 881 | 17,910 | 13,339 | 2,013 |

## Document checks

The 182-page PDF was built with Tectonic from the single ASCII TeX file.
The audit found 226 source labels, 892 internal links,
27 cited works and 25 embedded fonts. All internal targets
resolved. Each of the 226 source labels matched the actual page
of its PDF destination. A second build supplied SyncTeX locations. All
182 of its pages rendered identically at 108 dpi. Page geometry
and the TeX logs were checked. The Section 21 arithmetic cross-check matched
35 formulas and 36 coefficient and degree pairs.
An independent integer calculation read the printed polynomial data for
Examples 16.5 and 16.6. It checked the polynomials, elementary matrix
products, positivity and shift equivalence identities at lags 18 and 20.
For the matrices in Corollary 18.5 and Proposition 18.6 it checked the
characteristic polynomials and lag-seven identities. The nonrealization
and class-count conclusions use the mathematical proofs.

Author and AI declaration fields remain blank. Filling them may change pagination.

The text comparison matched 242 statement numbers,
equation numbers and source headings or phrases to the indicated PDF pages.
The proof guide contains 180 rendered PDF regions and 87 additional
entries for supporting arguments. Its 3,432 statement output entries resolve
to 3,326 distinct Lean declarations. Offline tests checked the search
and navigation logic on 7,248 type and source selections and 9,107 local
references. The automated checks exercise the search, navigation and data. They do not test browser rendering.

## Reproduce

[Quick start and verification commands](README.md#verify-the-proofs) · [More detail](GUIDE.md#reproducing-the-checks)

In the [project directory](README.md), use the pinned dependencies and
run `python verify.py`. Use `python verify.py --check-built` to require the
existing build to be current, replay it, and rerun all seven Lean checks. The local
run used `--lake` and `--packages` to select the pinned toolchain and checkouts.
The optional additional check is `lake env leanchecker --fresh --verbose Paper`.
For the paper, run `tectonic sse-decidability-identification.tex` from the PDF directory.
The [SHA-256 manifest](SHA256SUMS) uses paths relative to the repository root. It covers the release files except the checksum list itself.

| File | SHA-256 |
| --- | --- |
| TeX | `79fcdea8b8f8c88fa4644a6d3ab7b97e9e3c00890208c55af339eee61cc095a0` |
| PDF | `25218d5813201a0b28d9f788e2ea568690fbc8940d04011891cd4b02d296a761` |
