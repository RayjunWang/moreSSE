# Strong shift equivalence is decidable and an SSE-based zero-knowledge identification

[![Lean proofs and examples](https://github.com/RayjunWang/SSE/actions/workflows/lean.yml/badge.svg)](https://github.com/RayjunWang/SSE/actions/workflows/lean.yml)
[![Statement comparison and fresh kernel replay](https://github.com/RayjunWang/SSE/actions/workflows/replay.yml/badge.svg)](https://github.com/RayjunWang/SSE/actions/workflows/replay.yml)

[Paper (PDF)](pdf/sse-decidability-identification.pdf) · [TeX](pdf/sse-decidability-identification.tex) · [All 77 statements](docs/STATEMENTS.md) · [97 equations](Formulas.md) · [Lean proof guide](GUIDE.md) · [Verification](VERIFICATION.md)

Given square nonnegative integer matrices **A** and **B**, can a program decide whether to join them by a finite chain of steps of the form **RS → SR**? [Theorem 1.1](SSE.lean) proves that a total computable solver exists. On a positive input it returns a word of rectangular factors that certifies the answer. Matrix orders may differ and may be zero.

| Result | Where to start in Lean |
| --- | --- |
| Theorem 1.1. Decision and a checkable word | [Decision](SSE.lean) · [Certificate and products](Paper/ProductsChecked.lean) |
| Theorem 1.2. Mixing criterion with periodic data | [Forward action](Paper/ForwardPrescribed.lean) · [Periodic paths](Paper/ShortCriterion.lean) |
| Theorem 21.1. Space and time for the Boolean decision | [Binary machine](Paper/FormatDynamical.lean) |
| Theorem 21.2. Bound on shift equivalence lag | [Lag estimate](Paper/LagBinary.lean) |
| Theorem 22.1. Conditional identification after sequential learning | [Hypothesis](Paper/SessionPremise.lean) · [Guarantees](Paper/SingleIdentification.lean) |

**Scope.** The matrix decision and complexity results do not depend on a security assumption. Theorem 22.1 assumes hardness for the precise sampling distribution and witness relation in the paper. It proves a conditional statement in a circuit model. Hardness itself remains unproved. The lag estimate and the length of a shortest strong shift equivalence word are different quantities.

## Verify the proofs

Use Git, [Elan](https://github.com/leanprover/elan) and Python 3.10 or later with its standard library. Run these commands from the extracted repository root. On Windows the Python command may be `py -3`. The first build needs network access to fetch Lean **4.33.1**, Mathlib **`0df444a360eaa60ab8c11dca51a86af692955474`** and the other [pinned dependencies](lake-manifest.json). Keep the manifest unchanged.

```sh
python3 -B scripts/check_release.py --checksums
lake exe cache get
python3 -B scripts/check_release.py --packages-dir .lake/packages
python3 -B verify.py
python3 -B scripts/examples.py
```

The first command works offline. The full build covers 2,936 library modules and can take several hours. [`verify.py`](verify.py) uses one Lean thread and builds one dependency chain at a time to limit peak memory. If interrupted, rerun it. The combined solver is the largest individual compilation. Allow room for Mathlib and several gigabytes of local build products. For a smaller download, `python3 -B scripts/ci.py --prepare` fetches the Mathlib imports used by this project.

To check only the decision theorem after fetching dependencies, use `lake build SSE` followed by `lake env lean -DwarningAsError=true Audit.lean`. To check a completed full build without rebuilding, use `python3 -B verify.py --check-built`.

The [project replay](ReplayManuscript.lean) rechecks theorem bodies. The [axiom audit](VerifyManuscript.lean) follows dependencies of all project declarations and permits only `propext`, `Classical.choice` and `Quot.sound`. See the [verification record](VERIFICATION.md) for the counts and the handling of generated helpers. For a further replay including imported libraries, run `lake env leanchecker --fresh --verbose Paper`. Both replays use Lean's kernel.

## Find a proof

Start with the [statement index](docs/STATEMENTS.md). Its links point to the [concordance](Concordance.md), the paper and the [type checks](Statements.lean). Open [ProofGuide.html](ProofGuide.html) locally after extraction for offline search, source excerpts and printed formulas. The correspondence with the prose is a mathematical judgment. Lean verifies the formal statements with their explicit hypotheses.

```lean
import Paper

#check WilliamsSSE.strongShiftEquivalence_decidable
#check WilliamsSSE.Paper.main_results
#check SSEID.Circuit.OneProtocol.checked_identification
#print axioms WilliamsSSE.Paper.main_results
```

The [detailed guide](GUIDE.md) includes a binary checker example and instructions for tracing dependencies.

## Try a certificate

After `lake build SSE` the following example goes from the two-by-two all-ones matrix to the one-by-one matrix with entry 2. The two rectangles are a column and a row of ones. Multiplying them in one order gives the all-ones matrix. Reversing the order gives 2.

```sh
python3 -B algorithm/codes.py examples/codes.json > certificate.json
lake env lean --run Checker.lean certificate.json
```

The expected output is `valid`. The [Python solver](algorithm/README.md) is a separate reference implementation. Its equivalence to the formal solver and the JSON parser are outside the proof. The [Lean wrapper](Checker.lean) uses the proved checker on decoded inputs. Rejection of a proposed word says nothing about the existence of another word.

## Errata and deviations

The [record for this manuscript](docs/ERRATA-AND-DEVIATIONS.md) lists **0 confirmed errata and 4 grouped formalization choices** covering matrix codes, orientation, the machine model and the identification premise.

## GitHub Actions

Both workflows are manual. Select [Lean proofs and examples](.github/workflows/lean.yml) or [Statement comparison and fresh kernel replay](.github/workflows/replay.yml) in the Actions tab. Each runs five jobs in sequence to fit the [hosted job time limit](https://docs.github.com/en/actions/reference/limits). The build cache is scoped to the workflow run. The replay workflow also compares the printed Lean types to the offline guide and replays from an empty environment. The badges target `RayjunWang/SSE`. A workflow has a status only after it has run on GitHub.

## Source and citation

The project supplies the proofs and examples. Lean supplies the kernel. Mathlib and the other dependencies supply imported libraries. Their sources are fetched at the recorded versions. No local development checkout, paid service, private dependency or precompiled project file is required.

For a precise citation, give the manuscript title, statement number and the revision or [source digest](SHA256SUMS). No new license is granted by this archive. Upstream dependencies retain their own licenses.

**Preparing a submission.** Fill the [author field](pdf/sse-decidability-identification.tex#L71) and [AI declaration](pdf/sse-decidability-identification.tex#L527) in a separate submission copy. The checksums cover the exact release files. The offline guide also records the TeX and PDF hashes and page numbers. Editing or recompiling the paper in place invalidates the edition checks.
