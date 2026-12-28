---
id: TP01-C741-P
type: primary-source-audit
subject: "Provenance, porting, proof objects and dependencies for the lower-density reading of 741(i)"
status: "Two pinned sources replayed and cross-checked in Lean 4.33.1, with additional inferences and interventions identified separately"
depends_on: [TP01-C741, TP01-C741-L, TP01-C741-R, TP01-C741-X]
keywords: [epistemology of mathematics, epistemic dependence, proof assistants, types, provenance, proof replay, witness identity]
---

# Why two successful checks do not count as two discoveries

**Suitable for quotation.** The pinned Pauzner file and the attributed port both refute the lower-density version of 741(i) and identify the same set. Reuse is explicitly acknowledged. The ProofXiv entry points to the port. Two local runs support the conclusion that each pinned file can supply the stated negation. The number of links cannot count independent sources. Neither file supplies the complete additive basis X constructed here.

## 1. Text, records and replayable declarations

The original problem in [Erdős (1994), p. 263, §1.5](741.md) says “density” without qualification. Here we take it as positive lower density at both levels. Natural numbers start at zero. A summand may be repeated. Put $\ell(S)=\liminf_{n\to\infty}|S\cap[0,n)|/n$. The question is

$$
  Q(L):\quad \forall A\subseteq\mathbb N,\quad \ell(A+A)>0\ \Rightarrow\
  \exists T,O,\ A=T\mathbin{\dot\cup}O,\quad \ell(T+T)>0\ \land\ \ell(O+O)>0 .
$$

I treat positive lower density as an explicitly listed modern variant. Whether the formula merits checking as a reading is a matter of textual judgement and mathematical practice. The kernel checks the expressions in the table below. Dates are UTC.

| Date or revision | Source and location | Reportable fact | Limit |
|---|---|---|---|
| From 2026-10-29 | [Formal Conjectures PR 7679](https://github.com/google-deepmind/formal-conjectures/pull/7679), [metadata extract](../TP01/evidence/741-records.json) | Proposed catalogue amendment linking to a formal disproof. At collection its status was open and its head was `18ad83915ee25c212149910cb332f3b43e6ae3fa`. | There is no basis here for reporting a merge. The branch head also differs from the proof revision below. |
| `aa88a549a5c17fce7cc97aef62949ebab69e2fb9` | [Ilia Pauzner, lines 932–967](https://github.com/ilpauzner/formal-conjectures/blob/aa88a549a5c17fce7cc97aef62949ebab69e2fb9/FormalConjectures/ErdosProblems/741.lean#L932-L967) | `Erdos741.erdos_741.variants.lower` has type $\neg Q(L)$. [Line 374](https://github.com/ilpauzner/formal-conjectures/blob/aa88a549a5c17fce7cc97aef62949ebab69e2fb9/FormalConjectures/ErdosProblems/741.lean#L374) supplies `Erdos741.CounterexampleA`. | Three unrelated catalogue declarations use placeholders. The whole file cannot be described as placeholder-free. |
| 2026-11-27 10:56:40 | [Left to Solve PR 5190](https://github.com/lefttosolve2/open-math-agents/pull/5190), merge commit `4cf3c8a08f12430426461790190c76627c007abd` | [Lines 18–20](https://github.com/lefttosolve2/open-math-agents/blob/4cf3c8a08f12430426461790190c76627c007abd/proofs/Erdos741.erdos_741.variants.lower.lean#L18-L20) credit Pauzner and identify the adapter. Line 322 defines `CounterexampleA` in `Erdos741.LowerDensityCounterexample`. [Line 840](https://github.com/lefttosolve2/open-math-agents/blob/4cf3c8a08f12430426461790190c76627c007abd/proofs/Erdos741.erdos_741.variants.lower.lean#L840) is one step of an estimate. The final disproof at [lines 864–896](https://github.com/lefttosolve2/open-math-agents/blob/4cf3c8a08f12430426461790190c76627c007abd/proofs/Erdos741.erdos_741.variants.lower.lean#L864-L896) is named `OMA.disproof`. | A merge record cannot replace local checking. Attribution and tool use follow the file’s own report, with no independent authentication of identities or generation history. |
| `9097e2f90e66d2f6244209cb1c07f7120d17ec53` | [Line 57 of the catalogue used by the port](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/741.lean#L56-L60) | Here `Erdos741.erdos_741.variants.lower` is the positive $Q(L)$ with a placeholder proof. The port’s final declaration takes its type and proves its negation. | The same qualified name denotes contradictory statements in the two projects. Preserving the full name alone cannot recover what was proved. |
| Record listed 2026-12-10 | [ProofXiv](https://proofxiv.org/problems/erdos-problem-741-erdos-741-variants-lower) links to the [Left to Solve entry](https://lefttosolve.com/p/Erdos741.erdos_741.variants.lower) | Another retrieval route. | No grounds for counting a third proof or third independent check. |

I took the upstream revision for the port from `meta.upstreamCommit` in [the catalogue at merge](https://github.com/lefttosolve2/open-math-agents/blob/4cf3c8a08f12430426461790190c76627c007abd/data/catalog.json) and compared it with [line 43 of the tool](https://github.com/lefttosolve2/open-math-agents/blob/4cf3c8a08f12430426461790190c76627c007abd/tools/oma.sh#L43). I checked uniqueness of the problem identifier, file location, line number and statement prefix. I did not invoke online judging or submission services or reproduce the platform’s internal checking logs.

## 2. Checking the originals and the identity of the object

**Pinned sources.** Both projects specify Lean 4.33.1, Linux x86-64 compiler revision `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. Their `lake-manifest.json` files coincide, including the nine external libraries, among them Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The Git trees of `FormalConjecturesForMathlib` and `FormalConjecturesUtil` differ between the two projects. Shared external dependencies were built from source at the same commits, with separate in-project build outputs. See [project pins and catalogue evidence](../TP01/evidence/native741/pins.json) and [toolchain and hashes](../TP01/replay/native741-sources.json).

**Sense of “unaltered”.** The complete files remain unchanged byte prefixes, 52,710 bytes for Pauzner and 49,347 for the port. I gave the single-file modules the respective names `Source741` and `Port741` and appended [target queries and a restatement by prefix counts](../TP01/replay/targets/Native741.leaninc) and [reference extraction](../TP01/replay/targets/Boundary741.leaninc). Neither side substituted other imports or increased the heartbeat limit to pass the original proof. This replays specified files and dependencies. It does not reproduce every remote CI step. The added definitions, query programs, subsequent object comparisons and further conclusions belong to this study.

| Check | Pauzner file | Port |
|---|---|---|
| Root and positive-lower-density statement | [9 checks](../TP01/evidence/native741/origin.json), [output](../TP01/evidence/native741/origin.txt) | [9 checks](../TP01/evidence/native741/port.json), [output](../TP01/evidence/native741/port.txt) |
| Separately counted positive control for placeholders | `Erdos741.erdos_741.parts.i` does contain `sorryAx`. Placeholder warnings at lines 45, 979, 993 of the complete file. | The imported catalogue’s `Erdos741.erdos_741.variants.lower` does contain `sorryAx`. The port itself has only a module-documentation notice. |
| Put the other file’s 31 definitions through the set in `TP01.Compared`, retaining irreducibility markers and proving `equal_objects` | [Port definition equals the local original](../TP01/evidence/native741/origin-alignment.json) | [Original definition equals the set in the port](../TP01/evidence/native741/port-alignment.json) |
| Import the original object on each side and recompile the separation proof | [42 checks](../TP01/evidence/native741/origin-analysis.json) | [42 checks](../TP01/evidence/native741/port-analysis.json) |
| Recheck module declarations under their respective imports with `leanchecker` | [Success record](../TP01/evidence/native741/trace/origin-checker.json) | [Success record](../TP01/evidence/native741/trace/port-checker.json) |

The nine checks cover the root, set, four key lemmas, reformulation of density, negation in terms of counts and positive lower density for the named set’s self-sumset. Outside the positive controls, the checked targets use only subsets of `propext`, `Classical.choice` and `Quot.sound`. The `leanchecker` run uses the same kernel. It did not reprove all prior imports from an empty environment. Auditing a target and looking for other placeholders anywhere in a published file are distinct tasks.

**Reuse.** A [line comparison](../TP01/evidence/741-lineage.json) of the specified ranges keeps 769 lines on each side after ignoring blank lines, initial `--` comments, leading classification attributes and trailing spaces. Removing the two differences in irreducibility markers on `RParam` and `getCfg` yields agreement. The final 32 proof-body lines agree even in whitespace. Both arguments select special numbers to force one colour to be sparse at a designated scale. Acknowledgement, identity of the verified object and textual comparison together support reuse. Shared lemma names, the same proposition or similar prose alone would not warrant an equally strong conclusion.

**Limits for the same set.** The 42 checks above concern [inferences about the original set made in this study](741-separation.md). Its self-sumset has lower density exactly $1/8$, upper density 1, no natural density and arbitrarily long gaps, which persist under bounded displacement. The original positive lower bound $3/256$ alone entails none of these facts, still less full coverage. The complete additive basis [X](741-exact.md) has a separate construction and proof.

## 3. From similar texts to a restricted dependency graph

**Observation rule.** Start at the two negative declarations. For each constant reached, record separately the sets of constant names occurring directly in its type, in its value and in the constructor list of an inductive declaration. Values include readable theorem bodies and opaque values. Count each name once per category. Also store the module, name and kind. This graph omits argument order, local variables, identity of proof terms, tactic traces, compiler calls, physical devices and discovery history.

The [first-layer script](../TP01/replay/targets/Boundary741.leaninc) recursively expands local declarations within the checking file, stopping at each first imported name. The [second-layer script](../TP01/replay/targets/Trace741.leaninc) rereads compiled results through ordinary imports and continues extracting reachable records from `env.checked.get`. Unknown names and unsafe declarations trigger errors. It reads `c.value? true` directly instead of substituting an axiom query. In separate axiom checks Lean 4.33.1 may use an axiom table computed at compile time for imported declarations. See the [toolchain source](https://github.com/leanprover/lean4/blob/819816b2e0a3bf405af45ae5c7af2491d8f5bee6/src/Lean/Util/CollectAxioms.lean#L110-L156). Both checks share software and inputs. Statistical independence cannot be assumed.

| Observation | [Original](../TP01/evidence/native741/trace/origin.json) | [Port](../TP01/evidence/native741/trace/port.json) |
|---|---:|---:|
| Local records | 196 | 196 |
| Imported names used directly by locals | 786 | 790 |
| Modules containing these names | 158 | 158 |
| Declarations reached recursively along these relations, including root | 12,647 | 12,630 |
| Modules with reachable declarations | 490 | 490 |
| Edges distinguished by type, value and constructor | 275,631 | 275,058 |
| Reachable axioms | 3 | 3 |

The [rereader](../TP01/replay/trace741.py) cross-checks local records and first external module assignments obtained in the two passes. It checks that each node is reachable from the root, all edge endpoints occur in the table and names are unique. The graphs are stored as separate gzip files for the [original](../TP01/evidence/native741/trace/origin.jsonl.gz) and [port](../TP01/evidence/native741/trace/port.jsonl.gz). Each line is an array giving module name, declaration name, kind, names in the type, names in the value and constructors, in that order. Recalculation uses the deterministic order after decompression so differences of compression software do not count as evidential changes.

**Two alignments are reported because alignment requires judgement.** Replacing only the root and public namespace by common labels, while retaining local private prefixes, gives [only 92 matching local names](../TP01/evidence/native741/frontiers-compared.json). This largely reflects how module-private names are written. Next strip the initial `_private.<this-module>.0.` only for locals, align the root’s generated auxiliary names as well, retain all external names and reject collisions. All 196 local names now match. The first external layer shares 781 names, with five unique to the original and nine to the port. After recursion [the graphs share 12,628 names](../TP01/evidence/native741/control/summary.json), with 19 unique to the original and two to the port. Among common nodes, 11 declarations differ in the sets of names used by their values. All other inspected fields match. These are itemwise set relations under one observation rule. They do not establish definitional equality of proof terms.

The [module-header control](../method/38-intervention.md) reproduced the first-layer difference with the mathematical text fixed. Conversely, retaining even the name of every declaration can lose a crucial swap of arguments. See [T39](../method/39-order.md).

## 4. Reporting the common witness

The [joint check](../TP01/replay/paired741.py) first recompiles 26 dependency modules under 4.33.1. This support group is independent of the two original targets and uses only the standard library and the same external Mathlib. Within separate project directories, import the corresponding original target and these support files. Look up `TP01.Pair741.named_separation` directly in both outputs, [original side](../TP01/evidence/native741/paired/origin.txt) and [port side](../TP01/evidence/native741/paired/port.txt).

Let `TP01.Pair741.A₀` denote the local public `CounterexampleA`. The [joint declaration template](../TP01/replay/targets/Pair741.leaninc) recasts the refutation of the universal statement as `origin_blocks`, directly denying the existence of a qualifying partition of this set. The proof begins by assuming such a partition and reuses lines 868–896 of the port. For the new set `TP01.Interfaces.X`, check `X_selfsum`, `X_forces_zero`, `X_partition` and `TP01.Pair741.X_blocks` separately. The single final statement also covers exact densities, robustness to bounded movement, points in X arbitrarily far from the original, infinitude of a one-sided set difference and inequality of the sets. We need not guess what an unqualified terminal name denotes across files with no mutual import.

**Adaptation matters.** Relative to 4.27, the 4.33.1 support files add spaces after a few operators. The generated `Design` also imports `Mathlib.Data.Fintype.Sets` and supplies an explicit local `Subtype.fintype` instance for `Picks`. Automatic inference failed in this version. Ultimately the properties required of X were checked within each project separately. There are [120 checks of support files](../TP01/evidence/native741/paired/support.json) and 61 in each joint file. I do not claim that enumerations produced by noncomputable choices in different versions agree term by term.

**Scope of endorsement.** These results give explicit relations between two objects within one version and illustrate how evidential support for reference can be lost in transmission. They do not establish who first discovered any lemma or that X is the first complete counterexample. Nor do they withdraw an independently checked target merely because an imported file has a placeholder.
