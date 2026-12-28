---
id: TP01-REPRO
type: reproducibility-guide
language: en-GB
status: "Compiled from pinned inputs as of 2026-12-28. Two executions in the same cloud workspace."
related: [TP01-START, TP01-C741-P, TP01-C741-X, TP01-T40]
keywords: [reproduction, Lean, data validation, evidence index, public source]
---

# How to recheck the results

Run the commands below from the `TP01` directory of the extracted release. Choose the level you need. For the bilingual release as a whole, first consult [the edition checks](VERIFY.md) at the repository root. Write new results outside the package to preserve the originals for comparison. The minimal setup uses the Python 3.12 standard library. The `-B` option suppresses bytecode caches. Build third-party projects in your own isolated directory after inspecting source and build configuration. No script requires making a submission, contacting authors or accessing an online adjudication system.

## 1 Check existing evidence without installing Lean

```bash
python3 -B verification/verify.py
python3 -B verification/catalog.py --find named_separation
python3 -B verification/catalog.py --find X_selfsum
python3 -B verification/catalog.py --find conventions12
```

The first command verifies the files against the internal manifest, then checks declarations, stored output, underlying build logs, comparisons between two runs, interventions and declaration graphs. The other three commands display hits in different contexts. The reader at `assets/TP01-reader.html` also locates the records. The 2,805 target queries include earlier repeated subsets and checks across environments. They cannot be counted as 2,805 distinct conclusions. All 5 expected controls containing `sorryAx` are listed separately. An archive check confirms relations between its contents. Executing the compiler is a separate step.

```bash
python3 -B verification/verify.py --models
python3 -B verification/verify.py --documents
python3 -B verification/verify.py --browser
```

The switches may be combined. `--models` reruns 18 Python comparison programs, spherical parameter examples and catalogue experiments. `--documents` recomputes indexes with YAML metadata, BibTeX, CSL-JSON, the report HTML and the reader, then checks the PDF. `--browser` loads locally authored content offline in memory to retest the lookup experiments and search interface. None of these three checks requires Lean or accesses external pages. For digests alone use `sha256sum -c MANIFEST.sha256`. The comparison programs execute code in the package. No external authority has signed the hashes.

## 2 Environment, storage and isolation

| Item | Value used or requirement |
|---|---|
| System | Linux x86-64 with symbolic links, Python 3.12.14, Git 2.56.1 |
| Lean 4.27.0 | Compiler commit `db93fe1608548721853390a10cd40580fe7d22ae`. See [lean-toolchain](TP01/verification/lean-toolchain) for the project version. |
| Lean 4.33.1 | Compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` with corresponding `lake` and `leanchecker`. |
| Recomputing PDFs and indexes | PyMuPDF 1.26.6, PyYAML 6.0.3 and Pandoc 3.1.11.1. Extracting anchors from source texts requires only the first. |
| Page tests | Playwright 1.62.0, system Chromium 156.0.8078.79 and local fonts including Liberation and Noto CJK |
| Large builds | Built from source in this study. Allow tens of GB of writable storage. Lower concurrency saves memory. The first build of both dependency sets may take hours. Keep `.olean` files separate between versions. |

The SHA-256 of `lean-4.27.0-linux.tar.zst` from the [official Lean 4.27.0 release](https://github.com/leanprover/lean4/releases/tag/v4.27.0) in this run was `056e2dc8564fc064a801e69f3eb18c044b9b546bc8b0e5a2c00247f8a1cb8ce6`. For the corresponding file from the [official 4.33.1 release](https://github.com/leanprover/lean4/releases/tag/v4.33.1) it was `890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235`. Other installations matching the specified commits may be used. The scripts neither install toolchains nor alter global defaults. With unpacked distributions, prepend the corresponding `bin` to PATH in that shell before each block of commands and check `lean --version` and `lake --version`. Avoid colons in working directory paths.

Specify an empty workspace first. Preserve W between invocations. The Bash examples assume that the corresponding version has been configured outside the package. `--fetch` reads the specified inputs from public Git repositories, raw file services and arXiv. Alternatively supply prepared pinned sources. Lake itself may access remote services, so fully offline use requires all packages and build inputs in advance.

```bash
W="$(mktemp -d)"
printf '%s\n' "$W"
export LEAN_NUM_THREADS=1
```

## 3 Lean 4.27.0

To recompile only the standard-library part, no Mathlib or repository download is necessary.

```bash
python3 -B verification/run_checks.py --lean-only --save-evidence "$W/stdlib"
```

This step covers 30 modules and 204 axiom queries. The full procedure includes it. Run the following commands in the 4.27.0 environment. `--dry-run` prints only the plan. The real run fetches pinned APN source, external projects, separate versioned files, paper versions v1/v2 and the April branch. Neither `--out` nor `--input` may contain the other.

```bash
python3 -B replay/suite.py --input "$W/public" --out "$W/run427" --fetch --dry-run
python3 -B replay/suite.py --input "$W/public" --out "$W/run427" --fetch
python3 -B verification/compare_receipts.py --v427 "$W/run427/receipts"
```

- To check just the sources and both PDFs before the full run, execute `python3 -B replay/suite.py --input "$W/public" --out "$W/text" --fetch --sources-only`. The full run will reuse the download directory.
- After an interruption, confirm that the inputs and code are unchanged and append `--resume` to the same command. Completed steps are skipped for identical command lines. Partial build directories are retained. After an interrupted download, repeat the full download in a fresh empty directory, or restore and check any missing inputs and run `python3 -B replay/acquire.py --into "$W/public" --with-pdf --verify-only`. Completion records cannot rule out subsequent editing. Use a fresh output directory for changed code or versions.
- This round used separate, verified project and historical working trees specified by `--nexus`, `--history`, `--fork` and `--registry`. In the default layout the script obtains the APN history of six commits up to the pinned revision. Inputs and five text records were also checked separately under the default layout. Source builds require pinned commits and manifests. Substituting the current main branch is invalid. The initial source build log recorded 7,994 items and a subsequent incremental run 7,989. Lake job counts depend on the environment.
- The [public checks](TP01/replay/public_check.py) comprise 16 groups, including 12 original files with appended queries, 2 isolated excerpts, 1 lower-density port and 1 derivation at a different scale. Each `evidence/public/*.json` contains `part`, an input digest, version and axiom output. `APN12BUniformOnly` is a separate exercise from replaying the final original target.
- The [extension script](TP01/replay/extension_check.py) checks 159 modules and 908 queries under pinned public imports. All 84 modules and 473 queries from the earlier subset recur in this group. The 59 queries in the separately stored logs of 13 older modules also recur with corresponding outputs item by item. The early conditional integration in `evidence/history/conditional.lean.txt` takes auxiliary lemmas as parameters. For the final integration under public imports see `TP01.Replay.conventions12` at the end of `APN12BUniformOnly`.
- Step 21 **should** encounter a `DecidablePred` instance problem at `155:113` in the unmodified April original for Problem 26. The script checks for that expected failure. Reassess the diagnostic if the original passes in future. In Step 22 one route uses the May APN file and the other adds a local `open scoped Classical in` before the April target. The two upstream project trees differ. The 50 target queries on the latter route concern the repaired result. Two registry placeholder controls and a separate registration control do not count as proofs.
- Steps 23–29 check repeated enquiries, selection of material, joint selection by two offices and names. Steps 27–29 continued in a directory where upstream work was complete. Earlier steps were not recomputed in that continuation.

## 4 Lean 4.33.1

If §3’s download has not been run, obtain the external excerpts separately. Skip this command if `$W/public/extras` already exists.

```bash
python3 -B replay/acquire.py --into "$W/public" --extras-only
```

Use the same W in the 4.33.1 shell. Read the [pinned table of two projects and nine external libraries](TP01/replay/native741-sources.json) first, then run the following commands.

```bash
python3 -B replay/native_suite.py --workspace "$W/w433" --extras "$W/public/extras" --save-evidence "$W/r433" --fetch --dry-run
python3 -B replay/native_suite.py --workspace "$W/w433" --extras "$W/public/extras" --save-evidence "$W/r433" --fetch
python3 -B verification/compare_receipts.py --v433 "$W/r433"
```

The projects are Pauzner’s `aa88a549…` and `9097e2f9…` specified by the registry used for the port. The port file is pinned at `4cf3c8a0…`. The externally supplied port retains its original 49,347 bytes as a prefix. The original author’s text likewise retains its unmodified prefix. Auxiliary checks follow. We read `tools/oma.sh` statically without running it. Projects share only external libraries of the same version and verified fingerprint. Use `--built` only after both projects have been built in full. The second local run used this option. The workspace’s `origin` and `registry` pointed to previously verified base projects while `checks`, `paired` and the other checks started in new directories.

| Stage | Program | Scope |
|---|---|---|
| 1 | [native741](TP01/replay/native741.py) | Original files, 31 definitions from the other side, exact densities and gaps. Each project has 9, 1 and 42 target queries plus 1 placeholder control. |
| 2 | [trace741](TP01/replay/trace741.py) | Invokes the corresponding `leanchecker` on named targets. Recursively records declaration kinds, names used in types and values, and constructors from the imported environment. Full expressions and generation histories are omitted. |
| 3 | [intervene741](TP01/replay/intervene741.py) | 2×2 module comparison, single-word intervention, object equality, positive upper-density control and deliberate mismatch failure. 21 target queries. |
| 4 | [paired741](TP01/replay/paired741.py) | 120 queries across 26 support modules plus 61 joint checks per project. Generator and receipts identify interface adaptations. Public prefixes are unchanged. |
| 5 | [order741](TP01/replay/order741.py) | Swaps arguments within one environment. Identical graphs of referenced names but different ordered questions. 6 target queries. |

To resume by stage, use the actual commands printed by `--dry-run`, supply the same paths to **each stage script** and keep successful upstream products. Only after running `--native` separately will modules for `--align`, `--analysis` and later work be available. To recheck exported graphs alone, run the following three commands inside the package without starting Lean.

```bash
python3 -B replay/trace741.py --save-evidence evidence/native741 --audit
python3 -B replay/intervene741.py --save-evidence evidence/native741 --audit
python3 -B replay/order741.py --save-evidence evidence/native741
```

## 5 Interpreting the second verification

The [comparison](TP01/evidence/reproduction.json) records two sets of runs from one workspace. Of 84 files for 4.27 and 74 for 4.33 compared individually, 157 were byte-identical. The only difference was elapsed time in the first line of the expected failure, from 65s in the [first run](TP01/evidence/26-native-diagnostic.txt) to 35s in the [repeat](TP01/evidence/rerun/26-native-diagnostic.txt). All other bytes matched. A line containing an absolute build path was removed from both copies of this log. `--strict-bytes` counts even that timing change as a difference. A different machine, Python patch version, PDF parser, compression library, warning or actual result may produce differences on rerunning. Inspect the differences themselves.

The three compressed logs `427`, `433` and `433-projects` in `evidence/builds/` retain the underlying build outputs. The other three are rechecks with marked omissions of launch lines containing absolute machine paths. Use `gzip -dc evidence/builds/433-projects.log.gz` to read a log line by line. Precompiled caches had been unavailable in this workspace, so builds proceeded from source. Some compiled configurations from older, completed working directories were retained in compressed form to free space. This left the pinned sources unchanged. The package does not include those temporary artefacts.

The axiom table permits only subsets of `propext`, `Classical.choice` and `Quot.sound`, including the empty subset. `#print axioms` has limited scope and cannot guarantee that all imported items are free of placeholders. Repeat checks used the same kernel implementation and hardware. Printed propositions, version correspondences, interpretations of natural language in PDFs and normative premises still require independent scrutiny.

## 6 Regenerating the Chinese reading material

Place the modified version in a separate copy first. The source manuscripts are in UTF-8. The commands below update indexes in that copy and are for maintenance only. Keep original archives and modified results separately after editing.

```bash
python3 -B verification/reindex.py --write --pandoc
python3 -B verification/catalog.py --write
python3 -B report/render.py --html report/TP01.html --pdf "$W/report.pdf" --audit "$W/layout.json"
python3 -B report/reader.py --write
```

Rendering reads local content from memory. PDF font subsets and file identifiers may vary with the environment. Do not require identical bytes across rendered PDFs. Check text, bookmarks, external links, footer clearance and overflow. For scope of use, origins of code excerpts and modifications see [NOTICE](NOTICE.txt).
