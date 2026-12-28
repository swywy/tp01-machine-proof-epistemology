# Rights, attribution and exclusions

## Original material

The TP01 texts, translations, diagrams, interfaces, research code and analyses are shared for inspection and citation. This edition grants **no general open-source or open-content licence** over the original contributions. The rights available under applicable law, the hosting service’s terms and the separately applicable licences of third parties are unaffected. Publication identifies no individual author or institution. The repository account and technical commit identity are administrative labels.

AI assistance was used in the research, writing, translation and checking. The manuscript reports a bounded argument and tests. It has not undergone external peer review. A working proof, a recorded successful check, a reading of an original text, a judgement about a legitimate inference and a claim of priority require different evidence. Neither citation nor inclusion implies endorsement.

## Source records

The [per-file inventory](audit/file-inventory.tsv) gives each path a role, a rights category and a provenance pointer. The [upstream ledger](audit/upstream.tsv) records 29 input records at 28 distinct file addresses. Two keys denote the same Pauzner file. Each address includes a full commit, and each row records the SHA-256 of the corresponding file. The ledger distinguishes file headers from repository licences and lists four inputs used solely for configuration or metadata. It describes the basis for the material actually used here. It grants no permissions over unrelated contents of an upstream repository.

The [English notice](NOTICE.txt), [Chinese notice](TP01/NOTICE.txt) and [Apache License, Version 2.0](TP01/LICENSE-Apache-2.0.txt) accompany the applicable material. Public notices retained include Copyright 2025 Google LLC, Copyright 2025 The Formal Conjectures Authors, and Copyright 2026 The Formal Conjectures Authors. No project-wide licensing inference follows from the presence of an upstream licence file.

| Category in the inventory | Material and terms |
|---|---|
| `TP01` | Original research, editorial content and programs. No general licence grant. Contributions inspired by a method are credited in the text. |
| `REFERENCE` | Public bibliographic data, factual metadata and TP01 annotations or analysis. Identifiers and short quotations are attributed. Underlying publications retain their own rights. |
| `MIXED` | TP01 material with limited extracts, interfaces, adaptations, testimony or rendered content. Upstream terms continue to apply to the portions concerned. See the source groups below. |
| `RECORD` | Results, diagnostic output, declaration names, dependency records, hashes and check metadata. Code shown by tools, where applicable, retains upstream terms. Output is evidence only of the recorded checks. |
| `PDF` | Typeset TP01 documents with citations and embedded font subsets. See the [typeface notices](third-party/FONTS.txt). No standalone fonts are provided. |
| `NOTICE` | Attribution notices, licence texts and scope information. Their presence has no effect on the licensing of other material. |
| `INDEX` | Generated manifests, indexes and cross-references. The underlying works retain their respective terms. |

### External code and adaptations

1. **AlphaProof Nexus.** The [pinned APN directory](https://github.com/google-deepmind/alphaproof-nexus-results/tree/0647711a71183c1ea492ad60860776617ce1ea88/APNOutputs/ErdosProblems) and [licence](https://github.com/google-deepmind/alphaproof-nexus-results/blob/0647711a71183c1ea492ad60860776617ce1ea88/LICENSE) cover the source texts at issue. The [4.27.0 input table](TP01/replay/replay-sources.json) records their exact digests. The [historical conditional trial](TP01/evidence/history/conditional.lean.txt) adapts Problem 12 definitions, passes auxiliary results as parameters and adds local proofs. It carries an appended notice. The later check [under public imports](TP01/evidence/public/APN12BUniformOnly.json) has a different evidential status.
2. **Formal Conjectures.** The [4.27.0 dependency](https://github.com/google-deepmind/formal-conjectures/blob/7862bf6a6976c26acb086b6b2cec12ad1d92ce5d/LICENSE), [Pauzner fork](https://github.com/ilpauzner/formal-conjectures/blob/aa88a549a5c17fce7cc97aef62949ebab69e2fb9/LICENSE), [4.33.1 registry](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/LICENSE) and [April fork](https://github.com/mo271/formal-conjectures/blob/09c54540aa51cb40dff73660c94a82e2631386f8/LICENSE) licence texts have the same digest as the supplied Apache text. File headers for further problem versions are listed separately. The registry entry and external proof of [Problem 26](cases/26.md) are distinct. TP01 records the unmodified failure and the later local scope repair separately.
3. **Problem 741(i), lower density.** The [original](https://github.com/ilpauzner/formal-conjectures/blob/aa88a549a5c17fce7cc97aef62949ebab69e2fb9/FormalConjectures/ErdosProblems/741.lean#L932-L967) and [port](https://github.com/lefttosolve2/open-math-agents/blob/4cf3c8a08f12430426461790190c76627c007abd/proofs/Erdos741.erdos_741.variants.lower.lean#L1-L20) carry Apache headers. Lines 18–20 of the port credit Ilia Pauzner and identify @marcusbuffett as the adapter. The [ledger of lower-density inputs](TP01/replay/lower-ledger.json) preserves the source bytes’ hashes. The [port catalogue](TP01/replay/native741-sources.json) points back to a different revision of the registry. [ProofXiv](https://proofxiv.org/problems/erdos-problem-741-erdos-741-variants-lower) is a pointer to this work.
4. **How the code is used.** [Public checks](TP01/replay/public_check.py) append checks, isolate passages or adapt declarations in separate working directories. The [common-witness](TP01/replay/common/assemble.py), [thin](TP01/replay/common/assemble_thin.py) and [exact](TP01/replay/exact/construct.py) generators read a pinned external file, select lines and change intermediate statements, parameters and proofs. The [paired check](TP01/replay/paired741.py) combines the two objects in each project using explicit imports. The [intervention](TP01/replay/intervene741.py) and [order](TP01/replay/order741.py) scripts vary module declarations and order. Generated full source trees are excluded from this edition. Consult [the provenance note](cases/741-provenance.md) and [the construction of X](cases/741-exact.md) before attributing a result.

### Literature, outputs and typography

The [annotated bibliography](assets/sources.md) and [machine-readable records](assets/sources.jsonl) identify the source, version, locator and extent of consultation. They include factual publication metadata and, for 68 items, the digest and length of the PDF consulted. A fingerprint can concern an author manuscript or a bound volume. A digest is no authority to redistribute that file. Source summaries, short attributed passages, formulae and page references are retained to explain and criticise the argument. Longer source texts and publisher facsimiles are excluded.

Generated proof logs reproduce names, types and diagnostics from Lean, Lake and their dependencies. A copyright header suggested by a linter is part of a diagnostic. It cannot attribute a new TP01 proof to a third party. The [typeface notices](third-party/FONTS.txt) identify Liberation, Noto and DejaVu subsets, with the relevant SIL Open Font License and Bitstream Vera and Arev notices.

## Exclusions and retrieval

| Excluded material | Reason | How to inspect the source or verify the record |
|---|---|---|
| Full papers, PDF scans, privately held copies and page images | Access and republication rights differ. | Use the DOI, public version URL and checked-copy locator in the bibliography. The two preprint URLs and digests are also in [the corpus](TP01/evidence/corpus.json). |
| Complete third-party projects, dependencies, toolchains, compiled caches and generated source trees | Preserve the boundaries of source attribution, reduce the trusted payload and avoid shipping local binaries. | Follow [REPRODUCE.md](REPRODUCE.md). The acquisition scripts check the recorded inputs. The reader must inspect third-party build steps before executing them. |
| Left to Solve `data/catalog.json` and `tools/oma.sh` | The port’s file-level licence does not establish a general licence for these files. | The URLs, SHA-256 values and Git blob IDs are recorded [here](TP01/replay/native741-sources.json). The [verification code](TP01/replay/native741.py) reads the relevant script line as text. |
| Unedited operational records, environment-specific launch details, private identifiers and credentials | Outside the research record and unsuitable for public distribution. | [Editorial record](CHANGELOG.md) documents the changes. The evidence records the software versions, inputs and selected checks. Read the path-omission markers in the build logs literally. |

The [pin checker](scripts/inputs.py) can verify the public source ledger locally against available copies. Its optional download mode retrieves only the listed raw files and performs no build or submission. No live website is required for the ordinary integrity checks.
