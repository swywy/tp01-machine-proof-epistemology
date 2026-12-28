# Verifying this edition

The English and Chinese documents share one set of formal records under [TP01/](TP01/). Run the commands on this page from the **root of the extracted release or clone**. Start with a clean copy. Write test output outside it. Keep the code and data together. In particular, opening just the English PDF will not provide the adjacent local files.

## 1. Offline checks with Python 3.12

```sh
python3 -B scripts/verify.py
python3 -B scripts/index_en.py --find named_separation
python3 -B scripts/index_en.py --find X_selfsum
python3 -B scripts/index_en.py --find TP01-K31
```

The first command uses the standard library. It inventories the extracted copy, checks the bilingual alignment, verifies source pins recorded in the package, re-derives the translated result views, validates local links and checks the original evidence archive. It tests the English and original search commands. It performs no downloads and invokes no Lean toolchain. Reading a verification script before executing it is advisable.

The search for `named_separation` should include the following two hits.

| Lean version | Output | Declaration |
|---|---|---|
| 4.33.1 | [Original project, line 118](TP01/evidence/native741/paired/origin.txt#L118) | `TP01.Pair741.named_separation` |
| 4.33.1 | [Port project, line 118](TP01/evidence/native741/paired/port.txt#L118) | `TP01.Pair741.named_separation` |

The claim labelled K31 explains the comparison. The paths in `assets/proofs.jsonl` and in the evidence and query fields of `assets/claims.jsonl` resolve under `TP01/`. English note paths in `assets/notes.jsonl` resolve from the root. Relative links in the Markdown resolve from their containing document.

The [page concordance](PAGES.md) links all 32 pages to related material. It includes all 36 claim IDs and 32 selected query locations. The verifier matches these locations to the actual declaration names, the output lines and their target status. For example, p. 20 leads to the two Problem 12 transfer declarations in the whole-file run. See [the editorial record](CHANGELOG.md) for the original locator.

The command on p. 28 using `verification/catalog.py` is the original index entry point, run inside `TP01/`. It prints Chinese claim labels and the same two target records. The top-level English commands above print translated labels. For a simple byte check on a system with GNU coreutils, use `sha256sum -c SHA256SUMS`.

### What the manifests cover

- [SHA256SUMS](SHA256SUMS) lists every file except itself. [The inventory](audit/file-inventory.tsv) classifies every file, including both manifests. The length and digest cells for these two outer files are deliberately empty in the inventory to avoid a cycle. The Git tree records both files.
- [The Chinese manifest](TP01/MANIFEST.sha256) covers the 665 files alongside it. [The editorial record](CHANGELOG.md) lists seven differences from the original research archive. To preserve the early diagnostic, the conditional input was annotated at its end. The verifier checks the SHA-256 of the exact prefix preceding that comment.
- Verification fails on new unlisted files, symbolic links and changed hashes. Ignore only the root Git metadata. Scripts are invoked with Python, without relying on executable permission bits. Keep files in their original UTF-8 encoding and preserve line endings.
- Hashes test identity against the supplied inventory. They provide no independent authentication of ownership or of a publisher’s account.

## 2. Documents, models and local browser tests

For the tested versions see [the environment table in the research instructions](REPRODUCE.md). In the reference environment Python 3.12.14, PyYAML 6.0.3, PyMuPDF 1.26.6, Pandoc 3.1.11.1, Playwright 1.62.0 and system Chromium 156.0.8078.79 were available. See [the font notices](third-party/FONTS.txt) for the embedded families. Chromium must be discoverable as `chromium`. The browser tests use the self-contained HTML in offline contexts. They do not require website credentials.

```sh
python3 -B scripts/verify.py --models
python3 -B scripts/verify.py --documents
python3 -B scripts/verify.py --browser
python3 -B scripts/verify.py --full
```

The last command combines the first three options. It rechecks the stored proof evidence as well. It still does not compile any Lean program.

| Check | Scope and limit |
|---|---|
| [Bilingual alignment](audit/alignment.json) | Matches stable identifiers, citation keys, queries, input hashes, bibliography records and assessment keys. The 3,291 MathML TeX annotations match within each of 873 math-bearing blocks, allowing reordering within a block and the explicit [translation vocabulary](scripts/alignment.py) for text inside formulae. The paper check covers reference keys, code spans, table and illustration counts and the six display formula boxes. Natural-language equivalence still requires reading both versions. |
| [Document inspection](audit/documents.json) | Checks local destinations, reader identifiers and anchors, the syntax of external links and the absence of external resource loads in the six HTML files. Checks PDF metadata, bookmarks, extraction, glyphs, link destinations page by page and stored layout measurements. This does not establish that every external URL is still live. |
| [English reader](audit/reader-tested.json) | All 3,002 records are inspected structurally. The interactive test includes search, navigation and a layout sample comprising all 192 non-declaration records and two declaration records at each width. |
| [Every entry in both readers](audit/all-views.json) | A second test displays all 3,002 records in each language at 1,366, 730, 375 and 320 pixels. It checks the selected ID, presence of a visible heading and horizontal page overflow. Wide equations and code may scroll inside their containers. |
| [English experiments](audit/lab-tested.json) | Recomputes 861 configurations across five groups. Layout checks at 1,366, 390 and 320 pixels are separate. No reader outcomes were collected. |
| [Catalogue example](TP01/evidence/naming-examples.json) | Enumerates 42,884 small systems with 747,584 policies counted across systems. These finite model tests do not replace the general proofs. |
| [Historical replay comparison](TP01/evidence/reproduction.json) | Of 158 files from the second execution, 157 matched exactly. The only difference was the elapsed time in the first line of the expected April failure for Problem 26, with the diagnostic unchanged at 155:113. |

The [English reader](assets/TP01-reader.html) and [experiments](assets/TP01-lab.html) use no hosted application service. Some viewers display source or disable scripting. Open the unpacked HTML in a browser or consult the [claim table](assets/claims.md) and [full index](assets/contents.md). An automated offline load does not certify the behaviour of every file handler, device or browser extension.

## 3. Source acquisition and Lean

Read [REPRODUCE.md](REPRODUCE.md) for exact Bash commands, folder layout, versions, historical controls and expected diagnostics. **Change into `TP01/` before running its commands.** Two different Lean installations are required for the complete procedure. They should have separate build directories. Do not substitute the current branch for any fixed input.

| Version | Compiler commit | Target queries | Expected placeholder controls |
|---|---|---:|---:|
| Lean 4.27.0 | `db93fe1608548721853390a10cd40580fe7d22ae` | 2,432 | 3 |
| Lean 4.33.1 | `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` | 373 | 2 |
| Both contexts | Includes repeated checks | 2,805 | 5 |

The target dependencies are subsets of `propext`, `Classical.choice` and `Quot.sound`. A control must expose `sorryAx`. Full files may contain unrelated unfinished statements. A query about a target gives no guarantee about every other imported declaration. The two original #741 files were also checked with `leanchecker` from the corresponding toolchain. This uses the same kernel implementation. The deliberate wrong-statement failure and the unchanged April source error are not positive results. Consult [the provenance analysis](cases/741-provenance.md) and [the April case](cases/26.md).

The source-ledger command below is **optional**. It uses only raw public GitHub files, keyed locally by their digest. It does not build or execute them. Omit `--fetch` to check an existing directory of such files. The two full replay programs perform their own acquisition and project verification.

```sh
W="$(mktemp -d)"
python3 -B scripts/inputs.py --directory "$W/pins" --fetch
python3 -B scripts/inputs.py --directory "$W/pins"
```

## 4. Editable manuscript and catalogue

The [eleven source files](paper/text/) contain 32 numbered pages. Each `@@` header gives a page number, a section label and a heading. A `%%` line supplies the footnote. Double square brackets enclose a source key or page number, a vertical bar and the displayed text. [The renderer](paper/render.py) resolves the keys using the shared pinned source data and [supplementary links](TP01/report/links.json). [The stylesheet](paper/style.css) sets the screen and print typography.

To produce an independently rendered copy, use an output directory outside the release. The PDF is self-contained. An HTML copy needs the original directory layout to reach the other files in its navigation bar.

```sh
W="$(mktemp -d)"
python3 -B paper/render.py --html "$W/TP01-en.html" --pdf "$W/TP01-en.pdf" --audit "$W/layout.json"
python3 -B scripts/index_en.py --pandoc
python3 -B scripts/reader_en.py
python3 -B scripts/results_en.py
python3 -B scripts/alignment.py
python3 -B scripts/documents.py --markdown
python3 -B scripts/documents.py --compare-pdf "$W/TP01-en.pdf"
```

The rendering command writes to the chosen directory. The others compare against the edition. PDF bytes can change with font subsetting, dates, identifiers and software versions. The optional final command performs a strict comparison in the reference environment. A second rendering matched the stored HTML and layout report byte for byte. Its 32 pages matched the original English PDF in extracted text, links, bookmarks, metadata excluding creation and modification times, and rendered pixels at 180 dpi. Other software versions or installed fonts may give different results. The `--write` switches on the catalogue, reader, results, alignment, document and inventory utilities are intended for preparing a separately reviewed revision. Rebuilding a manifest will remove its value as an independent check of a modified working copy.

## 5. Exact source locations and editions

The [line ledger](audit/source-lines.tsv) records all 63 distinct GitHub line links across the two languages and release documentation. They point to 26 pinned files. Some are references to Lean internals or earlier catalogue versions outside the replay inputs. The ledger contains no source text. Each line digest covers the indicated physical lines, numbered inclusively from 1, preserving line terminators. The English correction for the last line of `CollectAxioms.lean` is listed alongside the original URL. The [page ledger](audit/page-links.tsv) records 24 distinct page links. These checks concern the location and version of evidence. They cannot validate the reading assigned to a passage.

- Two links in the preserved papers lead to article pages, where a browser may ignore a page fragment. For [Erdős 1975, physical page 9](https://www.numdam.org/item/AST_1975__24-25__295_0.pdf#page=9) and [Erdős 1995, physical page 3](https://revistas.usp.br/resenhasimeusp/article/download/74798/78366/0#page=3), use the PDF recorded in the `checked_url` column. The reference copies are identified by their digests.
- The source record `trust26` describes use of the published abstract and searchable portions of an author manuscript. The [author-manuscript link](https://philpapers.org/archive/DETTIM-2.pdf#page=14) returned HTTP 403 during preparation of this edition. No reference-copy digest was recorded for it. Its locator is preserved as reported. The [journal record](https://doi.org/10.1093/philmat/nkaf019) is a separate reference.
- All 68 PDF reference-copy records with a recorded digest were matched to the copies used in the study. File lengths and page counts were also checked. This is a check of the retained material, without a new survey of the literature or republication of the files.

To verify the referenced code bytes, the first command below downloads only the pinned source files that are absent from the chosen directory. The second checks an existing collection offline. The optional third command checks all 68 PDF reference copies if you already have lawful access to those versions, stored outside this release as `<citation-key>.pdf`. It requires PyMuPDF. It does not fetch papers.

```sh
W="$(mktemp -d)"
python3 -B scripts/locators.py --code-directory "$W/code" --fetch
python3 -B scripts/locators.py --code-directory "$W/code"
python3 -B scripts/locators.py --pdf-directory "$W/papers"
```

## 6. Checking the dedicated ZIP and Git bundle

The Git bundle is a complete, self-contained history for the initial release. It contains one commit on `main` and the annotated tag `v1.0.0`. The commit identity is a technical archive label with a reserved, non-deliverable `.invalid` address. The ZIP contains the files in that commit with one enclosing directory, without Git internals.

From the extracted root of a trusted copy, place the distribution ZIP and Git bundle in the directory *above* it. Either transport option can be omitted. To compare against an independently obtained full commit ID, add `--commit` with that ID.

```sh
python3 -B scripts/delivery.py \
  --bundle ../TP01-1.0.0.bundle \
  --zip ../TP01-1.0.0.zip
```

For a clone made from the bundle, the following commands run from the directory containing it.

```sh
git clone TP01-1.0.0.bundle tp01
cd tp01
git bundle verify ../TP01-1.0.0.bundle
python3 -B scripts/delivery.py --repository . --bundle ../TP01-1.0.0.bundle
python3 -B scripts/verify.py
```

The delivery checker validates the unpacked tree against its inventory and compares file bytes, branch, tag, root tree, object reachability and metadata. For a bundle, it indexes the entire pack in a temporary bare repository and checks every object, including any not advertised in a ref. It expects precisely the release history. A clone with later work or unrelated objects can correctly fail this check. The ZIP test checks the member data, headers, timestamps and archive boundaries of the separately built `TP01-1.0.0.zip`. Hosting services may generate alternative downloads with different archive metadata.

## 7. Replay during preparation of the English edition

On 28 December 2026 the proposed distribution’s own replay programs were used in fresh output directories. The [comparison](audit/replay.json) is separate from the [second run recorded in the paper](TP01/evidence/reproduction.json). Both compare against the same original evidence. No records from the original comparisons have been replaced.

| Toolchain | Procedure used for the edition | Files compared | Exact byte matches |
|---|---|---:|---:|
| 4.27.0 | `replay/suite.py`, steps 02–29, with local pinned source, history, April fork and registry inputs | 84 | 83 |
| 4.33.1 | `replay/native_suite.py --built`, with existing pinned projects and catalogue inputs | 74 | 74 |
| Combined | Counts of output files, including expected controls and diagnostics | 158 | 157 |

For the one difference, compare the [original diagnostic](TP01/evidence/26-native-diagnostic.txt), [second run](TP01/evidence/rerun/26-native-diagnostic.txt) and [edition run](audit/rerun/26-native-diagnostic.txt). The elapsed times in the first line are 65, 35 and 29 seconds respectively. All subsequent bytes agree. Each reports the same failure of the original April source for Problem 26 at line 155, column 113. The later local repair is a separate result. No other difference was allowed.

Both toolchains reused dependencies already built from source in the same research environment. The edition run recompiled the study’s formal checks against those dependencies, including the public files and the paired checks. It did not build two new dependency libraries from scratch, use an independent kernel or provide independent external replication. The run adds no new items to the 2,805 target queries reported by the study.

To recheck the recorded comparison alone from the repository root, run

```sh
python3 -B TP01/verification/compare_receipts.py --audit audit/replay.json
```

This command checks the file set and reference hashes. It also reads the changed diagnostic and checks that only the time field varies. To generate your own outputs, use [the compilation instructions](REPRODUCE.md). Keep all new files in a separate directory.
