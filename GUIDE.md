---
id: TP01-START
type: research-package
title: "When Does a Machine-Checked Proof Answer the Original Question?"
language: en-GB
subject: "Which judgements can an AI-generated formal proof pass on to the next researcher?"
status: "Bounded first-round question closed on 2026-12-28. English translation of a Chinese research manuscript, without external peer review."
related: [TP01-A2, TP01-C741-P, TP01-C741-X, TP01-T40]
keywords: [philosophy of technology, epistemology of mathematics, artificial intelligence, Lean, epistemic dependence, witness identity, co-reference]
---

# When Does a Machine-Checked Proof Answer the Original Question?

**Finding.** A catalogue that allows readers to dispense with a check assumes responsibility for it. If it hands the same inference to readers with different interpretations and undertakes to guard against specified objections, compatible grounds must be available for each authorised further use. If the catalogue can pass on only some example that works now, it cannot also guarantee that the same example in the original attachment works.

[Read the 32-page paper](paper/TP01-en.pdf) · [Scalable text](paper/TP01-en.html) · [Research log](research-log.md) · [Rechecking instructions](REPRODUCE.md)

## Navigating the archive

| Judgement to examine | Shortest route |
|---|---|
| Why might a correct proof fall short of a catalogue’s promise? | [Normative argument and seven objections](argument/answer.md) · [Comparison with prior work](argument/dispute.md) |
| What did the original text say and which proof answers which question? | [Original publication and readings](cases/741.md) · [Preprint links compared individually](cases/corpus.md) · [Original and port](cases/741-provenance.md) |
| May we use the same counterexample? | [Five profiles](cases/741-five.md) · [Definition and proof for X](cases/741-exact.md) · [Why finitely many additions cannot repair the original example](cases/741-separation.md) |
| Why do names, objects and division of labour affect the result? | [Named selection](method/36-joint.md) · [When the two forms of delivery are equivalent](method/40-naming.md) · [One declaration graph for two ordered questions](method/39-order.md) |
| Can the conclusion survive a change of set? | [Problem 125](cases/125.md) · [Problem 12](cases/12.md) · [Problem 26](cases/26.md) |
| Has anyone observed readers answering more accurately? | [Proposed experiment](argument/experiment.md). No participants were recruited. The power table is a design calculation. |
| How can the original outputs be verified? | [Reproduction instructions](REPRODUCE.md) · [Builds and comparisons](TP01/evidence/reproduction.json) · [Attribution](NOTICE.txt) |

**After extraction.** Open `assets/TP01-reader.html` in a browser and search for K31, `X_selfsum` or an author. Links connect judgements, conditions for refutation, literature and excerpts from the corresponding logs. Use `assets/TP01-lab.html` to vary readings, delivery requirements and rechecking arrangements. Both pages are self-contained and make no network requests. Only following external links to literature or repositories takes you to external sites. If you cannot run local scripts, consult the [contents](assets/contents.md), [claim table](assets/claims.md) and [annotated bibliography](assets/sources.md). Relative links in Markdown resolve from the containing file. English documents and the reader are at the top level of this edition. Code, verification output and the original Chinese text are under `TP01/`.

## Citing Problem 741(i)

On p. 263, §1.5 of the original 1994 publication, Erdős asks whether, if the self-sumset of A has positive density, A admits an exhaustive partition into two disjoint parts whose self-sumsets both have positive density. An addend may be used twice. The natural numbers include zero. Each row uses the same density in antecedent and consequent. The historical evidence varies in strength across the three readings.

| Reading | Answer | Traceable declaration | Object and limits |
|---|---|---|---|
| Positive natural density N | No | `Erdos741.target_theorem_0` in [Nexus 0647711a…](https://github.com/google-deepmind/alphaproof-nexus-results/blob/0647711a71183c1ea492ad60860776617ce1ea88/APNOutputs/ErdosProblems/erdos_741.parts.i.lean#L1486-L1504) | S is a counterexample, yet can be partitioned so both colour self-sumsets have positive lower density. |
| Positive lower density L | No | `Erdos741.erdos_741.variants.lower` in [Pauzner aa88a549…](https://github.com/ilpauzner/formal-conjectures/blob/aa88a549a5c17fce7cc97aef62949ebab69e2fb9/FormalConjectures/ErdosProblems/741.lean#L932-L967) | The self-sumset of A₀ has lower density exactly 1/8 and upper density 1. This project proves both exact values separately. It has no natural density. |
| Positive upper density U | Yes | `Erdos741.erdos_741.variants.upper` in the [isolated check](TP01/evidence/public/FC741UOnly.json) for the [registry 9d492049…](https://github.com/google-deepmind/formal-conjectures/blob/9d492049e42167b0d2fd58a9e91da3bf160172b5/FormalConjectures/ErdosProblems/741.lean#L228-L238) | A partition exists for every qualifying ambient set. For the version and original link see pp. 4–6 of the report. |

[Formal Conjectures #7679](https://github.com/google-deepmind/formal-conjectures/pull/7679) was still open at the time of checking. [Left to Solve #5190](https://github.com/lefttosolve2/open-math-agents/pull/5190) merged on 2026-11-27. The [final declaration of the port](https://github.com/lefttosolve2/open-math-agents/blob/4cf3c8a08f12430426461790190c76627c007abd/proofs/Erdos741.erdos_741.variants.lower.lean#L864-L896) is `OMA.disproof`. [ProofXiv](https://proofxiv.org/problems/erdos-problem-741-erdos-741-variants-lower) points to this record. Reuse, set equality, two executions and complete dependency equality are four judgements. The evidence supports the first three. The two extracted graphs of reachable names differ.

**X, constructed separately in this project.** In the [direct interface](TP01/replay/FCAPI.lean), `TP01.Interfaces.X` abbreviates `TP01.Exact.CounterexampleA`. The declaration `X_selfsum` gives $X+X=\mathbb N$. The theorem `X_forces_zero` shows that for any two disjoint subsets, at least one has a self-sumset of lower density zero. The theorem `X_partition` gives the partition case. This X works for N, L and the bounded-gap obstruction. It draws on earlier configuration and digit methods. We derive no complete coverage from A₀’s positive lower density and make no claim of historical priority.

The [comparison in a single declaration](TP01/replay/targets/Pair741.leaninc) is named `TP01.Pair741.named_separation`. It is available in both the [4.33.1 original environment](TP01/evidence/native741/paired/origin.txt) and the [port environment](TP01/evidence/native741/paired/port.txt). Each gives the exact separation of A₀ and X, the partition obstruction and the extent to which bounded shifts still cannot repair the example.

## Scope of closure

This round answers the question of entitlement to unqualified handover under [specified institutional and evidential assumptions](argument/answer.md). A single issuing authority has an intersection criterion. Two offices selecting the same object directly have a component criterion. Where the offices can only enter local instructions, one must test designation of the target and constancy of co-reference, or directly check feasibility for this commission. The counterexamples and associated mathematical assertions are open to rechecking.

Open questions include universal standards for choosing readings, a unique historical authorial intention, whether the institutional reasons retain their force under alternative epistemologies, effects on actual readers and broader questions such as whether machines can possess mathematical knowledge. Editions of two papers, compilation success or failure in a particular environment, commands with the same name and author identities require separate assessment. This project gives no basis for deciding who first discovered a proof.

## Data access

`assets/notes.jsonl` gives each note’s YAML metadata, path and content digest. `claims.jsonl` records argument class, scope, citation keys and log locations for each claim. `sources.jsonl` separately records editions, pages or sections, depth of inspection and use. `proofs.jsonl` records project output, line number, role and Lean version for each axiom query. Bibliography tools can import `TP01.bib` and `TP01.csl.json`. Identifiers serve as internal reference keys. Counts of references, program configurations, files and checks cannot be read as numbers of independent discoveries.

The archive provides code, declaration outputs and evidence with stated scope. It excludes third-party papers in full, complete external code repositories, compilers and precompiled Mathlib. `TP01/MANIFEST.sha256` covers the Chinese archive. `SHA256SUMS` covers the bilingual edition, including that manifest. Digests cannot authenticate sources, execute a kernel or perform scholarly peer review.
