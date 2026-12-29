# When Does a Machine-Checked Proof Answer the Original Question?

*AI-generated proofs, the transmission of mathematical knowledge, and the identity of witnesses*

**TP01 · English edition 1.0.0 · 28 December 2026**  
AI-assisted research and translation. The manuscript has not undergone external peer review.

[English paper, 32 pages](paper/TP01-en.pdf) · [Evidence by page](PAGES.md) · [Research guide](GUIDE.md) · [Contents](assets/contents.md) · [中文原稿](TP01/report/TP01.pdf) · [中文导读](TP01/README.md)

A catalogue marks a problem “solved”. May its readers drop a conjecture from their lists? May they also reuse the counterexample in the attachment? The first permission can be justified while the second fails. This study asks what a catalogue owes its readers when a machine-checked proof is passed from one research setting to another.

## One case in three lines

Erdős problem 741(i) asks about partitioning a set whose sum with itself has positive density. The word *density* matters. Here the same reading is used on both sides of the question, repeated summands are allowed and the two parts must exhaust the original set.

| Meaning of positive density | Can the partition always be made? | What the evidence permits |
|---|---|---|
| Natural | No | [The APN set S](cases/741-five.md) obstructs natural density. It admits a partition with both self-sumsets of positive lower density. |
| Lower | No | [Pauzner’s set A₀](cases/741-separation.md) obstructs lower density. Its self-sumset has lower density 1/8 and upper density 1. It cannot meet the natural-density premise. |
| Upper | Yes | [The upper-density result](cases/741.md) answers this reading. Its affirmative conclusion cannot be used as a common answer to the other two. |

A further construction [X](cases/741-exact.md) supplies a common witness for the two negative answers. In [the Lean interface](TP01/replay/FCAPI.lean#L51-L64), `TP01.Interfaces.X` names `TP01.Exact.CounterexampleA`. The theorem `X_selfsum` gives X + X = ℕ, including zero. The theorem `X_forces_zero` shows that for any two disjoint subsets of X at least one self-sumset has lower density zero. See [the recorded signatures and axioms](TP01/evidence/extensions.txt#L1220-L1224) and [the joint comparison](TP01/replay/targets/Pair741.leaninc). The stronger coverage property belongs to this construction. It uses prior ideas and carries no claim of priority.

For the [provenance comparison](cases/741-provenance.md), two checked files use the same original counterexample. A port and a catalogue pointing to it do not establish further independent discoveries. See the [original report of the problem and subsequent readings](cases/741.md) before attributing any one reading to the historical authors.

## What the argument establishes

The proposed standard applies to a catalogue that authorises a particular further action for a specified audience, subject to a defined range of objections. When one authority can assess all the relevant situations, an unqualified authorisation requires a nonempty set of live situations and support for that action in each of them. The [normative premises and objections](argument/answer.md) explain why one might accept or reject this responsibility. A kernel cannot choose those premises.

A division of labour raises further questions. [Joint selection](method/36-joint.md) examines whether two officials can select an identical authorised object on local information. [Co-reference](method/40-naming.md) asks when the same decisions can be implemented through local catalogues. The results are conditional on the specified observations, available actions and criteria of success. They leave open the historical question of intention, broader theories of mathematical knowledge and the practical effects on readers. The [experimental design](argument/experiment.md) has no participants or measured outcomes.

## Read or reproduce

Download and unpack the entire [audited v1.0.0 release](https://github.com/swywy/tp01-machine-proof-epistemology/releases/tag/v1.0.0) to retain relative links. Open the [standalone paper](paper/TP01-en.html), [searchable reader](assets/TP01-reader.html) or [interactive experiments](assets/TP01-lab.html) locally. A repository’s HTML source view does not run the applications. Search the reader for `K31`, `X_selfsum` or `named_separation`. External links are optional.

From the **repository root**, using Python 3.12 and its standard library, run

```sh
python3 -B scripts/verify.py
python3 -B scripts/index_en.py --find named_separation
```

The first command checks the packaged records offline. The second locates the two specific Lean outputs alongside related records. See [edition checks](VERIFY.md) for model, PDF and browser tests and [reproduction from source](REPRODUCE.md) for the two Lean toolchains. The latter guide’s commands run **inside `TP01/`**.

| Material | Entry point |
|---|---|
| Editable paper and print layout | [Source sections](paper/text/) · [Styles](paper/style.css) · [Renderer](paper/render.py) |
| Three argument notes, 14 cases and 40 method notes | [Guide to the 61 indexed documents](assets/contents.md) · [English log](research-log.md) · [中文日志](TP01/research-log.md) |
| 36 judgements and their limits | [Claim table](assets/claims.md) · [Annotated bibliography of 95 records](assets/sources.md) · [BibTeX](assets/TP01.bib) · [CSL JSON](assets/TP01.csl.json) |
| Formal evidence | [Query index](assets/proofs.jsonl) · [Saved evidence](TP01/evidence/) · [Replay programs](TP01/replay/) · [Local checks](TP01/verification/) |
| Translated result labels | [Eleven JSON views](assets/outputs/README.md) · [Bilingual vocabulary](assets/labels.json) |
| Scope and provenance | [Editorial changes](CHANGELOG.md) · [Third-party terms and omissions](RIGHTS.md) · [Attribution](NOTICE.txt) · [Pinned inputs](audit/upstream.tsv) |
| Integrity | [Per-file inventory](audit/file-inventory.tsv) · [SHA-256 checksums](SHA256SUMS) · [Document audit](audit/documents.json) · [Translation checks](audit/alignment.json) |

The index counts **2,805 target axiom queries**, including repeated checks in different contexts, and **five separate placeholder controls**. It does not count distinct theorems. The two toolchains are Lean 4.27.0 and 4.33.1. Executions share a research environment and should not be counted as independent replication by different groups.

A [further replay for this edition](VERIFY.md#7-replay-during-preparation-of-the-english-edition) produced 158 output files. Of these, 157 matched the original files byte for byte. The one difference was elapsed time in the expected failure for Problem 26. See the [file-by-file comparison](audit/replay.json).

## Citation and rights

*When Does a Machine-Checked Proof Answer the Original Question?* TP01, English edition 1.0.0, 28 December 2026. Include the relevant section, claim ID or declaration and the commit used. [Citation metadata](CITATION.cff) uses the archive label. No personal author, affiliation or DOI is supplied. The hosting account identifies the repository owner only.

The archive contains original work and third-party material under different terms. No general open-source or open-content licence is granted for the original work. Consult [rights and source records](RIGHTS.md) before redistribution.

## Collaborator

- [<img src="https://github.com/rhinolorin-hue.png" width="32" height="32" alt="rhinolorin">](https://github.com/rhinolorin-hue) rhinolorin (@rhinolorin-hue)
