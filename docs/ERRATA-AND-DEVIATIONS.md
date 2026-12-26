# Errata and deviations

This record compares the formal statements with the [included manuscript](../pdf/sse-decidability-identification.pdf). The [TeX source](../pdf/sse-decidability-identification.tex) has SHA-256
`79fcdea8b8f8c88fa4644a6d3ab7b97e9e3c00890208c55af339eee61cc095a0`. Locations use that edition's numbering. An erratum is a confirmed defect in the printed assertion. A deviation records a choice of representation, convention or proof detail. Repeated uses count once. No confirmed erratum affects Theorems 1.1, 21.1, 21.2 or 22.1. The [axiom audit](../VerifyManuscript.lean) permits only `propext`, `Classical.choice` and `Quot.sound`. The hypothesis of Theorem 22.1 occurs in its type.

| Source | Errata | Deviations |
| --- | ---: | ---: |
| Strong shift equivalence is decidable and an SSE-based zero-knowledge identification | 0 | 4 |

## SSE manuscript

### Errata

None.

### Deviations

1. **Section 1, Theorem 1.1 and (1.1).** The paper starts with square matrices. For computability, Lean uses an order and a list of natural numbers. [`decode`](../Definitions/Def_WilliamsSSE_Matrices.lean) reads the list in row-major order, fills missing entries with zero and ignores excess entries. Every matrix has a code by [`Checks.decode_surjective`](../Solutions/Sol_WilliamsSSE_direct.lean#L13413). [`Words.checked_solver`](../Paper/ProductsChecked.lean#L46) relates a returned word to the checker and the two products. This makes the solver total on codes and retains order zero.
2. **Theorem 1.2 and the finite character in Sections 3–4.** In the [elementary step](../pdf/sse-decidability-identification.tex#L716) `A = RS → B = SR`, the first factor `R` acts on columns from `B` to `A`. The paper takes `tS` as the forward column action from `A` to `B`. Lean uses the inverse map and reverses the corresponding matching when passing between conventions. The sign change in [`Forward.symbols`, `Forward.basis` and `Forward.inverse`](../Paper/ForwardDelta.lean) gives the positive Dennis–Stein basis in the paper. [`Forward.primitive`](../Paper/ForwardPrescribed.lean#L28) states the criterion in the forward convention.
3. **Section 21, Theorems 21.1 and 21.2.** The machine statement fixes an explicit bit encoding, finite control, tape bound and step count. [`Language.both_languages` and `Language.encoded`](../Paper/FormatDynamical.lean) distinguish general bit strings from encoded pairs. [`ShortLag.binary_lag`](../Paper/LagBinary.lean#L18) expresses the lag estimate using the same input length. The estimate concerns shift equivalence. In the strong case there is a further condition on the product after a delay. It gives no bound on the shortest strong word.
4. **Section 22, Theorem 22.1.** Lean spells out the experiment with fixed-width bit strings and nonuniform circuit families. [`OneProtocol.premise_iff`](../Paper/SessionPremise.lean#L39) identifies the hypothesis expressed with the original matrix checker with [`Encoding.BitHypothesis`](../Paper/BitExperiment.lean#L26). [`OneProtocol.checked_identification`](../Paper/SingleIdentification.lean#L42) uses that premise and a single generator family. The equivalence of the two formulations leaves the hypothesis in place.

## Proof route

The [combined solver](../Solutions/Sol_WilliamsSSE_direct.lean) supplies the computability theorem. The [paper modules](../Paper.lean) prove the additional statements and their connections. The paper often treats several steps together. The [concordance](../Concordance.md) records the corresponding declarations, including 20 supporting entries marked **Combined**. The difference between a finite family of declarations and a single displayed theorem does not change the quantifiers on the chosen data.

## Outside scope

The [statement index](STATEMENTS.md) identifies every numbered statement. Lean checks the formal propositions. Reading them against the mathematical prose requires judgment. Historical and priority claims, the bibliography, hardness of the stated search distribution and correspondence of the separate Python implementation with the formal solver are outside the formal claims.

## References

The source for this comparison is the manuscript identified above. Its [bibliography](../pdf/sse-decidability-identification.tex#L13085) provides background. The [Lake manifest](../lake-manifest.json) specifies the versions of the imported Lean libraries.
