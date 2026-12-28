# Editorial record

## 1.0.0 · 28 December 2026

First bilingual edition of the completed TP01 study. The time stamps in the log belong to the research, including its earlier conjectures, failures and corrections. They do not date the translation or this release.

### English text and evidence

- The [English edition](paper/TP01-en.pdf) follows the [Chinese paper](TP01/report/TP01.pdf) page by page, including its appendices. The title is idiomatic in English. The first person throughout the translation preserves the perspective of the manuscript. It names no individual author.
- The edition includes the three argument notes and their stimulus data, all 14 case notes, all 40 method notes, the guide, reproduction instructions, bibliography and [research log](research-log.md). The note IDs, claim IDs, Lean identifiers, citation keys, observations of source status and record locations have been retained.
- English captions and labels accompany the offline reader and lab. [Eleven translated views](assets/outputs/README.md) retain the values in the structured results. The programs continue to compare outputs with their original reference files. Chinese text in software strings and original diagnostics is retained where changing it would change the evidence.
- Added a top-level guide and verification program, a file inventory, bibliographic and rights information, and checks comparing the two readings of the archive. The new history is independent of the research working directory.
- Page 27 gives the journal details for Tsoukalas et al. The article in [*Science* 394(6820), 234–239](https://www.science.org/doi/10.1126/science.aej2213) (2026) and [arXiv:2605.22763v2](https://arxiv.org/abs/2605.22763v2) have separate records. The discussion of pp. 36–37 in v2 uses the preprint’s pagination. Page 28 identifies the working directory and the 4.33.1 orchestration script. The flag `-B` keeps Python from writing bytecode into the archive.
- The count of 2,805 target axiom queries includes a subset rechecked later and repeated declarations in different contexts. Five expected placeholder controls are separate. No count of distinct theorems or independent proofs is inferred.

### A directional correction in the notes

In [the Chinese note on Problem 125, §2](TP01/cases/125.md), the sentence immediately before §3 says that transferring **positive** lower density from Sₛ to D requires the finite-translate estimate. The [English note](cases/125.md) preserves the statement as a report of the wording and marks a correction. The inclusion Sₛ ⊆ D alone gives that implication. The finite-translate estimate gives the reverse implication for positive lower density. For the zero lower density implication from D to Sₛ, inclusion again suffices. This leaves the displayed inequalities, the negative conclusion, the formal proofs and the original Chinese wording intact.

### Corrected evidence locations

On p. 20 the Chinese paper locates the two transfer declarations for Problem 12 in the supplementary uniformity check. The English footnote is marked as corrected. The two keys `TP01.Replay.changed12` and `TP01.Replay.from12B` occur in [the whole-file record](TP01/evidence/public/APN12B.json#L32-L41) and [its output](TP01/evidence/public/APN12B.txt#L1378-L1393). The [other record](TP01/evidence/public/APN12BUniformOnly.json#L292-L296) includes `TP01.Replay.conventions12`. These are different checks. The original claim index already points to the correct output.

The [English provenance note](cases/741-provenance.md) points to lines 110–156 of the pinned Lean 4.33.1 source file `CollectAxioms.lean`. Its Chinese counterpart records 110–157. The file ends at line 156. The relevant explanation and implementation are within the corrected range. This is a locator change only.

### Public Chinese archive

All 666 paths in the Chinese research archive are represented. Of these, 659 have identical file contents. Seven differ for the stated reasons.

| Path under `TP01/` | Change |
|---|---|
| [research-log.md](TP01/research-log.md) | Four lines omit or shorten administrative and machine-specific details. All research entries, their order, time stamps, limitations, reported failures and substantive corrections remain. |
| [NOTICE.txt](TP01/NOTICE.txt) | Identifies the public edition and its treatment of administrative details. |
| [evidence/history/conditional.lean.txt](TP01/evidence/history/conditional.lean.txt) | A trailing Apache attribution and modification notice follows the historical input. All input bytes and diagnostic line numbers are preserved. |
| [assets/notes.jsonl](TP01/assets/notes.jsonl) | Recomputed log digest. |
| [assets/TP01-reader.html](TP01/assets/TP01-reader.html) | Rebuilt with the edited log. |
| [evidence/reader-tested.json](TP01/evidence/reader-tested.json) | Retested the rebuilt reader. |
| [MANIFEST.sha256](TP01/MANIFEST.sha256) | Recomputed hashes for the public archive. |

The original Chinese PDF, proof sources, query log files, compiler inputs used by the replay scripts, and historical comparison results have not been rewritten. The historical conditional input is the exact prefix before the appended notice. See [rights](RIGHTS.md) and [scope of verification](VERIFY.md) for the exclusions, recorded runs and limits.

### Checks for the English edition

The [page concordance](PAGES.md) connects both manuscripts to the same claim identifiers. New tests cover the selected declarations, both sets of links and all 3,002 entries in each offline reader at four widths. A [further execution of both replay procedures](VERIFY.md#7-replay-during-preparation-of-the-english-edition) reused the source-built dependencies and compared the results against the originals. The 158-file comparison is recorded separately in [the edition audit](audit/replay.json). No new findings or additional target queries are counted.
