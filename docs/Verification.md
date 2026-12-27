# Verification and Reproduction

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Proof guide](Proof.md) ·
[Module inventory](Modules.md) ·
[Clean replay log](verification/clean.log) ·
[Finite audit output](verification/finite.out) ·
[Optical audit output](verification/optical.out) ·
[Palomar static log](verification/registry.log) ·
[Input manifest](verification/sources.sha256)

This document records the clean single-pass formal verification executed on a
dedicated `x86_64` Linux host on 2026-12-27 UTC (`12:57:16` to `13:08:41` UTC),
independent finite-size combinatorial and optical audits, and the offline
`PalomarSubmission` static audit performed on this standalone repository.

## Observed timings and resource usage (`x86_64` Linux)

Starting from a clean checkout extracted via `git archive` (tree
`bc7ff6360df8cdf825f9f13bcb956329b59aebf4`) with only the nine pinned public
dependencies restored into `.lake/packages` (no prior project `.lake/build`,
`.lake/config`, or `.olean` files), the single-pass verification
[`VERIFY_JOBS=2 bash scripts/clean.sh`](../scripts/clean.sh) completed in
**684.17 seconds (11 minutes 24 seconds)** with exit status `0`, zero build
errors, zero build warnings, and dual-kernel Lake Comparator acceptance of all
43 comparison targets. The complete raw output is preserved verbatim in
[clean.log](verification/clean.log).

| Stage | Elapsed time (s) | Sampled peak RSS (KiB) | Outcome |
| --- | ---: | ---: | --- |
| Clean build (`Solution` and `Challenge`) | 521.92 | 3,960,540 | 18,673 jobs; all 209 `Cycles` modules + `Challenge` + `Solution` built, 0 errors, 0 warnings |
| Static source & metadata audit | 0.31 | 204 | 212 `module` Lean files, 43 matched slots, 0 forbidden primitives |
| Pinned dependency audit | 0.26 | 184 | 9 pinned packages clean; `Challenge` `trust_level: high` |
| Exact rational finite checks (`scripts/finite.py`) | 0.11 | 160 | Exact byte match against [finite.out](verification/finite.out) |
| Axiom check (`Axioms.lean`) | 2.37 | 4,555,520 | 43 `#check` types verified; all 290 declarations use only `[propext, Classical.choice, Quot.sound]` |
| Lake Comparator total (`scripts/compare.sh`) | 159.42 | 7,286,552 | Single export compared and replayed on both kernels |
| &nbsp;&nbsp;of which `leanexport` | 32.02 | 7,171,888 | Exported `Challenge` and `Solution` (522,100,820 B) |
| &nbsp;&nbsp;of which `con-ron --jobs=2 --verified` | 13.01 | 496,160 | `con-ron: accepted 63602 declarations (--verified)` |
| &nbsp;&nbsp;of which Lean default kernel (`leanchecker`) | 88.06 | 866,084 | `Lean default kernel accepts the solution` / `Your solution is okay!` |
| **Total single-pass verification** | **684.17** | **7,308,400 (~6.97 GiB)** | **Passed (`2026-12-27T13:08:41Z`)** |

In [`scripts/measure.py`](../scripts/measure.py), `seconds` measures wall-clock
duration per stage, `largest_child_maxrss_KiB` records Linux
`getrusage(RUSAGE_CHILDREN)` peak RSS, and `sampled_tree_rss_KiB` sums
descendant RSS at ~1-second intervals (individual kernel rows report
single-process peak sampled RSS and first-to-last observation span). Both
replay kernels verified the exact same `Solution` export file:
**522,100,820 bytes**, SHA-256
`b243382c0a127bea5419eb63d0664d516d80cc5dcb56f2d377cb41a7d4248341`. The total
wall time (11.4 min; `con-ron` ~12–13 s) and peak tree RSS (~6.97 GiB) sit well
within Palomar's default `palomar-namespace-16x32-v1` runner envelope (31.4 GiB
RAM, 350-minute job budget, 60-minute initial `con-ron` cap).

## Scope of formal and independent checks

1. **Independent specification and proof separation.**
   [`Challenge.lean`](../Challenge.lean) (999 lines, 47,205 bytes) imports only
   `Mathlib` and shares its public definition preamble verbatim with
   [`Cycles/Statement.lean`](../Cycles/Statement.lean),
   [`Cycles/Probe.lean`](../Cycles/Probe.lean), and
   [`Cycles/Outcome.lean`](../Cycles/Outcome.lean). Each of the 43 public
   theorems in `Challenge.lean` uses a private statement-only postulate
   `private axiom spec_*`. [`Solution.lean`](../Solution.lean) and all 209
   imported modules under [`Cycles/`](../Cycles/) never import `Challenge.lean`,
   contain zero `sorry` or extra axioms, and prove all 43 targets concretely.
2. **Axiom whitelist audit.**
   [`Axioms.lean`](../Axioms.lean) executes `#check` on all 43 comparison
   targets and `#print axioms` on 290 declarations (all 43 comparison targets
   plus 247 key intermediate theorems). Every declaration depends exclusively
   on `propext`, `Classical.choice`, and `Quot.sound`.
3. **Dual-kernel Lake Comparator replay.**
   [`scripts/compare.sh`](../scripts/compare.sh) checks that the committed
   [`comparator.json`](../comparator.json) omits `external_kernels` (as
   required for Palomar submission), writes a temporary configuration enabling
   `con-ron --jobs=2 --verified`, and runs `lake comparator` inside Linux
   `bubblewrap` namespaces (`scripts/bwrap-threads.sh` hashes each replay input
   read-only and restores deterministic single-thread and hash-seed variables
   after `--clearenv`). Both `con-ron` (63,602 declarations) and Lean's default
   kernel accepted the identical export.
4. **Independent deterministic finite-size checks (outside `comparator.json`).**
   * [`scripts/finite.py`](../scripts/finite.py) (output archived in
     [finite.out](verification/finite.out)) uses exact Python integers and
     rationals (`fractions.Fraction`) to verify: (i) all 5,914 permutations of
     sizes $0 \le N \le 7$ across 204 ordered threshold pairs; (ii) all 56
     occupation counts on 3 orbitals ($0 \le N \le 5$) across 9,341 sewn return
     paths; and (iii) explicit positive-weight zero-net-winding histories at
     $`L_{\mathrm{phys}} \in \lbrace 5, 6, 11 \rbrace`$ on both axes with
     $N = 4 V$ partitioned into two cycles of length $N/2$ carrying windings
     $`\pm 2 L_{\mathrm{phys}} (L_{\mathrm{phys}} + 1)`$ (illustrative examples,
     not thermal lower bounds).
   * [`scripts/optical.py`](../scripts/optical.py) (output archived in
     [optical.out](verification/optical.out)) uses deterministic `float64`
     NumPy linear algebra (tolerance $`3 \times 10^{-10}`$, no randomness) on
     regular sectors of lengths $`5 \le L_{\mathrm{phys}} \le 8`$ to cross-check
     exact Ising ground energies, gaps, Toeplitz–Cauchy determinants, thermal
     four-chain Matsubara integrals, and at $`L_{\mathrm{phys}} = 5, \beta = 125`$
     all $`20 \times 2^{20}`$ single-boson hops against the ground-state Lehmann
     sum (`contact = 2.588854382`, `F = 0.010358938`).

## Post-verification standalone packaging and fingerprints

After the 2026-12-27 Linux verification run (whose 227-input digest recorded in
[clean.log](verification/clean.log) was
`d62d7ed48490986e088e7b0e0826f48301ee495c9817096a89899a1addb3a8b9`), this
standalone repository updated only English documentation, Palomar v0.4
metadata, and packaging scripts (`README.md`, `formalization.yaml`,
`CITATION.cff`, `docs/`, `.github/workflows/palomar-preflight.yml`,
`scripts/check.py`, and path/header updates in `scripts/{audit.py,verify.sh}`)
together with comment-only cleanup in 9 `.lean` files removing private monorepo
commit hashes and internal note labels (`Challenge.lean`,
`Cycles/{Statement,Classes,Kernel,Modes,Perron,Sticks,Tile,Uniform}.lean`).
**Every non-comment Lean token across all 212 `.lean` files is byte-for-byte
identical to the VM-verified build**, as verified by the comment-stripped
digest enforced in [`scripts/check.py`](../scripts/check.py).

| Item | Checked value |
| --- | --- |
| Verification host (VM run) | `x86_64` Linux, Bash, Python 3.12.3, `bubblewrap 0.12.0` |
| Lean | `4.36.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Lake | `5.0.0-src+611c117` |
| Mathlib | `v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (9 pinned packages) |
| `con-ron` (Linux VM run) | `v4.37.0-rc2`, SHA-256 `ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de` |
| `LICENSE` SHA-256 | `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30` (verbatim Apache-2.0) |
| VM pre-packaging inputs (227 files) | `d62d7ed48490986e088e7b0e0826f48301ee495c9817096a89899a1addb3a8b9` |
| Non-comment Lean SHA-256 (212 files) | `cf16eb54833a8d33f30971737bafcf96d55c3eafbf626da0f73d5c3b31364acf` |
| Current Lean SHA-256 (212 files) | `1e5e9b6298a493fc0ee1cb425893acc7a77e2db936f238d4122b7f63a99bfbf7` |
| Current Inputs SHA-256 (230 files) | `d599286f2267950fd528ac5b90e237f1f9d12e624c4c7bd902d3a8a8375d4027` |
| Lean source inventory | 212 `module` files, 21,089 physical lines; longest file `Challenge.lean` (999 lines, 47,205 bytes) |
| Standalone checkout size | `240` files, `1,125,764` bytes (~1.1 MiB; limit 500 MiB) |

## PalomarSubmission static checks

Against a clean checkout of
[`PalomarRegistry/PalomarSubmission`](https://github.com/PalomarRegistry/PalomarSubmission/tree/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8)
at commit `e6254aed82dfc3bace3b4a7109c2c29a1cca56e8`, we ran its metadata
validator (`submission_contract.py`), source inspector
(`source_requirements.py`), comparator and manifest checks
(`verify_submission.py`), and ORCID validation against this standalone
repository. All static checks passed, as recorded in
[registry.log](verification/registry.log).

## Reproducing from a fresh checkout

Offline manifest and exact rational stress checks (no Lean installation required):

```sh
python3 -B scripts/check.py --manifest
python3 -B scripts/finite.py
```

Full Linux single-pass build, audit, and dual-kernel comparator replay (with
`elan`, Lean 4.36.0, `/opt/palomar/bin/con-ron`, `/opt/palomar/bin/bwrap`, and
`PalomarSubmission` installed):

```sh
export PATH="$HOME/.elan/bin:/opt/palomar/bin:$PATH"
export LEAN_NUM_THREADS=1 LEAN_IMPORT_WORKERS=1
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONHASHSEED=0
export GIT_OPTIONAL_LOCKS=0
lake exe cache get
VERIFY_JOBS=2 bash scripts/verify.sh
```

On GitHub Actions,
[`.github/workflows/palomar-preflight.yml`](../.github/workflows/palomar-preflight.yml)
invokes the official `PalomarRegistry/PalomarSubmission` workflow pinned at
`e6254aed82dfc3bace3b4a7109c2c29a1cca56e8` on `palomar-standard-v1` (requiring
the repository to be public).

## Limitations of local verification

The timings and peak memory above were observed on a dedicated `x86_64` Linux
verification host rather than Palomar's hosted CI runner. Hosted GitHub Actions
execution, advisory `nanoda` replay, Palomar Registry acceptance, and
independent peer review lie outside this local verification record.
