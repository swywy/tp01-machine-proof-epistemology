---
id: TP01-T39
type: theorem-and-measurement
subject: "Identical constant-reference graphs, item by item, and opposite mathematical answers"
depends_on: [TP01-T11, TP01-T38, TP01-C741-P]
status: "Two control files compiled separately in the same Lean 4.33.1 project. Both closures rechecked row by row."
keywords: [interpretability, identity, proof objects, order, formalisation, technological mediation]
---

# A question can be reversed without changing a single name

One might accept the negative result of [T38](38-intervention.md) and retain a more modest proposal. Different graphs cannot directly establish distinct discoveries. Yet suppose we record the root, each module, the constant names occurring in the type and proof body, and constructor relations, doing the same recursively for every reachable item. If the resulting graphs agree exactly, perhaps we can safely merge answers bearing the same name.

The following counterexample concerns records retaining all these data while **discarding the order of application in expressions**. Both records are experimental files designed for this study. They use two actual sets and checked mathematical relations. We make no claim that any existing database retains only such data.

## 1 Ask about two genuinely different objects in opposite orders

Use Boolean labels 0 and 1 to select $A_0,X$ respectively. The former is Pauzner’s original example used in the port and the latter the [new set](../cases/741-exact.md). Put $D_0=A_0+A_0$ and $D_1=X+X$. Ask $S(i,j)$, whether $D_i$ is a proper subset of $D_j$. Two checked facts suffice to compute the entire table.

- $D_1=\mathbb N$, checked by `TP01.Interfaces.X_selfsum`.
- $D_0\ne\mathbb N$, checked by `TP01.Original.not_all`. Its lower density is exactly $1/8$, a further fact unnecessary here.

Thus $S(0,1)$ is true, $S(1,0)$ false, and both diagonal entries false. Let $V(i,j)$ mean that the Boolean expression $(!i)\land j$ evaluates to true. In the [source](../TP01/replay/targets/Order741.lean), `comparison` proves $\forall i,j,\ V(i,j)\leftrightarrow S(i,j)$. The declarations `strict` and `reversed` also check the two specific directions separately. This gives two files with the same name, compiled in different empty directories and each ending with just one answer. Here is the text actually printed.

```lean
theorem TP01.Citation.answer : verdict false true ↔ smaller false true :=
comparison false true
```

```lean
theorem TP01.Citation.answer : verdict true false ↔ smaller true false :=
comparison true false
```

Both equivalence theorems in the [forward](../TP01/evidence/native741/order/forward.txt) and [reverse](../TP01/evidence/native741/order/reverse.txt) outputs are true. The strict-inclusion questions they answer have opposite truth values. The answers introduce no contradiction in a single logical theory. The experiment never imports the two identical fully qualified names into the same namespace.

## 2 How graph equality was checked

Both roots are named `TP01.Citation.answer` and both belong to the module `Report741`. No renaming is needed this time. The names used in the root’s type form the set

```text
Iff, Bool.false, Bool.true, TP01.Citation.smaller, TP01.Citation.verdict
```

The names used in the value form the set

```text
Bool.false, Bool.true, TP01.Citation.comparison
```

Neither item has a constructor list. The reachable declarations below them come from the same compiled artefacts and therefore use the same classification. A separate program read the items individually, yielding the following observations.

| Observation | Forward | Reverse |
|---|---:|---:|
| Declarations | 7,345 | 7,345 |
| Modules of origin | 315 | 315 |
| Categorised edges | 134,904 | 134,904 |
| Axioms | 3 | 3 |
| Strict inclusion | True | False |

**Beyond counts.** We sorted both decompressed records by declaration name and compared module, name, kind, names used in type, names used in value and constructors row by row. We also compared the entire decoded maps, checked each reference led to a known node and checked that no isolated node was added or omitted. The records agree. The [forward](../TP01/evidence/native741/order/forward.jsonl.gz) and [reverse](../TP01/evidence/native741/order/reverse.jsonl.gz) records are independently readable. Both raw serialisations have SHA-256 `1c6164da8dbb8f498b45d2fa4c0b86cdd48a7eae34896eeae2d13cf46af3cf73`. The hash helps verify files. Full comparison of the data establishes set equality separately.

## 3 An impossibility claim and a minimal repair

Let G denote this projection and a and b the two experimental entries. Suppose a function f on these inputs alone returned judgements exactly equivalent to the truth of the question asked in each entry. Then

$$
 S(0,1)\ \leftrightarrow f(G(a))\ \leftrightarrow f(G(b))\ \leftrightarrow S(1,0).
$$

The endpoints have opposite truth values. Hence no such f exists. Assuming equality of two arbitrary inputs, `TP01.Citation.no_readout` checks this negative claim in Lean. An [extraction and rechecking program](../TP01/replay/order741.py) determines equality for the actual inputs separately. We make no claim that Lean itself proves the reader or the Python implementation correct.

In a dossier with only these two possibilities, a supplementary field with two values is necessary and sufficient. One could record the first label or the ordered pair at issue. If the task becomes “did both equivalence theorems pass individually?”, both pass and this direction bit is unnecessary for that task. In an open archive a direction bit plainly cannot resolve all other ambiguities.

**Objections that directly block the counterexample.** Retaining full types, or application nodes and ordered argument edges, distinguishes the inputs. Reading the printed text above also reveals the difference. Indexing entries by the complete source-file digest keeps the versions apart. The example alleges no failure of these methods. It shows that even after being told that all reachable declarations have been recorded, we should ask what the record contains about each.

## 4 How does this differ from proof irrelevance?

In [T11](11-lean.md) two original witnesses differ, the existential proposition is the same, the proof values are equal under Lean’s proof irrelevance, and the reader asks which original object can be reused. In this example the ordered arguments of the two questions differ and the full types distinguish them. The loss occurs when exporting a graph of names. The two limitations can arise independently. Keeping a proof script or an intelligible derivation also leaves open any object correspondence missing from the older record.

Together with [T38](38-intervention.md) this yields a symmetric warning. Graph difference cannot establish two independent discoveries. Graph equality alone cannot authorise a directional answer. For maintainers concerned only with shared dependencies, such a graph remains useful for locating entries potentially affected by an error. To settle which claim is true, who proved which claim or which object a reader may reuse requires separate records of ordered assertions and their correspondence to references.
