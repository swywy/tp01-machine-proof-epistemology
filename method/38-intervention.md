---
id: TP01-T38
type: controlled-recompilation
subject: "Reading a proposition, using it as a premise and tracing its source"
depends_on: [TP01-T9, TP01-C741-P]
status: "Two pinned projects, six controlled recompilations and a separate positive and negative comparison of upper and lower density. Lean 4.33.1."
keywords: [algorithmic explanation, technological mediation, propositional reference, counterfactual evidence, axioms, dependency graphs]
---

# Does a refutation borrow the truth of a placeholder proof in a registry?

Consider a specific concern. A registry writes an unproved positive proposition as a theorem and closes it with a placeholder. The author of a port then writes `¬ (type_of% @Erdos741.erdos_741.variants.lower)`. Could the proof pass only because it is placed alongside the very proposition it purports to refute?

One objection deserves serious consideration. After importing such a registry, the environment contains the positive statement with its placeholder and also yields the negation. That opposition is dangerous if all values in the environment can be used freely. Simply showing that the file passed leaves the worry in place. Yet blanket rejection of the file would also discard a refutation that made no use of the positive statement’s proof.

## 1 How do we test three kinds of dependence?

| Question | Reproducible observation | Finding in this case |
|---|---|---|
| Where was the type obtained when the declaration was constructed? | Read line 864 and the registry version. Replace the input supplying the type. | The target formula was indeed taken from the registry. In another snapshot the same name points in the opposite direction. A name search alone is inadequate. |
| Does the proof of the negation use the positive statement as a premise? | Trace target axioms and names. Remove the registration module entirely and check a premise-free version after leaving the local context. | We found no such use in the file examined. The refutation holds even in an environment lacking this registry proof value. |
| Whose work reached this point through which transformations? | Consult the attribution and compare pinned source, dates and scope of the port. | Enough to record the reported reuse. A kernel graph cannot recover authorship, inspiration or model invocation history. |

The first check also has limits. It establishes the static source of the type and the substitutability of the same formula. It did not record every elaborator call. The second makes no claim that Lean implementations or hardware are infallible.

## 2 Remove the placeholder value and retain the question

Extract the three-line positive statement P from the registry version fixed by the port. Check that `lowerDensity` occurs exactly three times. Change the import to `FormalConjecturesUtil` alone. In a local section introduce `hTP01 : P` and give the declaration type `¬ (type_of% @hTP01)`. This keeps the original fully qualified name out of the new file. Preserve the 32 lines of proof at lines 865–896 byte for byte. After leaving the local section, require separately

```lean
theorem TP01.Scoped.direct : ¬ (P) := OMA.disproof
```

P here abbreviates an expression which the actual program writes out verbatim from the extraction. If h were genuinely used as a premise, the declaration obtained on leaving the section would require another argument of type P and could not directly fill this goal. Both actual declarations underwent axiom queries. For the whole file, the first layer of imports and the scope of the theorems used, see also the [provenance record](../cases/741-provenance.md).

This intervention uses a modified file. Running it left the original unchanged. That a proof can be rewritten independently of P does not by itself show that the original made no use of P. The original’s own axioms and declaration trace support that further conclusion.

## 3 Which changes would invalidate the same 32 lines?

Take the same auxiliary lemmas again in the project used by the registry. Compile two new attempts under the same filename in separate directories. Both use the same local variable name, new theorem name and proof text. The [first run succeeds](../TP01/evidence/native741/control/matching.txt) on the original reading. Then change only the three occurrences of lower density in the question to upper density, leaving every word of the proof untouched. The [diagnostic](../TP01/evidence/native741/control/switched.txt) appears at the first use of positivity of the self-sumset’s lower density. The premise calls for positive upper density and receives positive lower density. Later the partition supplies positive upper density to two estimates requiring positive lower density. The successful run ends with one extra axiom query. There are no further changes before or within the two main declarations.

The first error on its own does not show that the step is beyond repair. Positive lower density entails positive upper density, and that conversion is missing. The difficulty lies in the converse move from positive upper to positive lower density for the two colours. More directly, [a separate successful affirmative proof for upper density](../TP01/evidence/native741/control/upper.txt) answers the question affirmatively under the same version and registry dependencies. Its target formula has the same digest as the failed attempt’s. We took lines 1–34 and 62–238 of the [earlier upper-density file](https://github.com/google-deepmind/formal-conjectures/blob/9d492049e42167b0d2fd58a9e91da3bf160172b5/FormalConjectures/ErdosProblems/741.lean#L228-L238), changed the project import, removed the classification, replaced `answer(True)` with `True` and opened the `Classical` scope. The first attempt without that scope failed to synthesise several finite-type instances. We report this as a port with [four adjustments](../TP01/evidence/native741/control/upper.json). Replay of the original 4.27 source has its own receipt. Exclusion of the negation presupposes the soundness of the formal system accepted here.

## 4 Changing one word in an import

First fix the mathematical text of §2, including the declaration altered to use a local parameter. Vary two factors in a crossed design. The [input table](../TP01/evidence/native741/pins.json) gives the pinned project commits. Both header styles use the filename `Variant741`. For each cell, import separately, compare the 31 definitions up to `CounterexampleA` with the original and check `TP01.Compared.equal_objects` successfully.

| Compilation conditions | Original author’s project | Registry project |
|---|---|---|
| `module`, `public import`, `@[expose] public section` | [196, 786](../TP01/evidence/native741/control/origin-module.json) | [196, 786](../TP01/evidence/native741/control/port-module.json) |
| Ordinary file and ordinary `import` | [196, 790](../TP01/evidence/native741/control/origin-legacy.json) | [196, 790](../TP01/evidence/native741/control/port-legacy.json) |

The first number counts local declarations reachable from the root. The second counts distinct imported names directly referenced from local declarations. We checked set equality declaration by declaration and category by category, beyond equality of counts. The first row reproduces the original author’s first-layer graph and the second reproduces the port’s. See [§3 of the provenance record](../cases/741-provenance.md) for alignment rules. A difference in project names alone cannot explain the observed difference, although several header settings have also varied here.

Now fix the registry project, the first-row header and all remaining text. Add one of the following lines in each run.

```lean
import FormalConjecturesForMathlib.Data.Int.Order.Basic
import all FormalConjecturesForMathlib.Data.Int.Order.Basic
```

The two files differ only in `all` and its adjacent space. They also have identical `#synth Preorder ℤ` and `#synth PartialOrder ℤ` commands. An [ordinary import](../TP01/evidence/native741/control/port-regular.txt) supplies the relevant structures via the existing conditionally complete order instance. With [all contents imported](../TP01/evidence/native741/control/port-all.txt), the instances from [lines 20–21 of that module](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjecturesForMathlib/Data/Int/Order/Basic.lean#L20-L21) appear. For example, in `M_end_ge_16._f` the former shows `Int.instConditionallyCompleteLinearOrder`, while the latter shows two names from the private section of that file. In this control, toggling one word sufficed to reproduce the two first-layer graphs in the preceding table. The identities of the sets are also compared directly in the [first](../TP01/evidence/native741/control/object-port-regular.txt) and [second](../TP01/evidence/native741/control/object-port-all.txt) runs.

**Scope.** We observed visibility under import rules and references actually occurring in declarations. We did not prove, for each differing name, that this is the only causal path to the difference. The controls did not each traverse the entire external transitive closure anew. A change of graph cannot establish sameness of the two proofs in every respect, and modifying scripts does not reconstruct a history of discovery.

## 5 Epistemological objections and replies

**An objector might say that inputs shaping a question are surely grounds of a kind.** That depends on which step the grounds are to support. To cite this registry as evidence that this very proposition was adjudicated at publication, its commit is indispensable. On whether we can accept the refutation without accepting the truth of the positive registry statement, the original axioms, reachability graph and deletion intervention all supply grounds. If the registry misprinted the question, retract the former correspondence. The negation of the mathematical expression already fixed may remain warranted. An error in a shared lemma used by the proofs calls for scrutiny of both refutations. Deleting one index is insufficient. These are distinguishable duties of correction.

**Another objection is that experts already know that imports change instances.** Indeed. We claim no discovery of scoping rules. Here the controlled reproduction of the same differences in a real certificate under dispute rules out citing that difference as grounds for a second independent discovery. Together with [T39](39-order.md) this gives a two-way test. Neither sameness nor difference of graphs alone decides a handover task.

The package includes the full [program](../TP01/replay/intervene741.py), [comparison results](../TP01/evidence/native741/control/summary.json) and source digests for each run. The control named `origin-module` uses the original author’s project but takes its proof text from the port. Please cite originals and controls separately.
