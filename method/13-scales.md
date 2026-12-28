---
id: TP01-T13
type: theorem-with-proof
subject: "The same existence theorem and use table may still fail to identify one reusable inference"
status: "Lean 4.27.0 checks arbitrary finite numbers of scales. Python also enumerates small instances directly."
depends_on: [TP01-C741-B, TP01-T11, TP01-T12]
keywords: [information retention, proof step, witness, explainability, mechanism, additive basis, counterfactual]
---

# Where one bit suffices, why can retaining a hundred original answers still cost more?

## 1 Removing all differences in conclusions

The [five witnesses for Problem 741](../cases/741-five.md) do differ in use. A strong objection holds that a complete answer table for each density definition would remove any further issue about reusing proofs. Here we construct **witnesses to the same existence question** agreeing on all four judgements U, N, L and G, then ask whether readers can carry on with one specific inference. This test concerns unchanged reuse of a designated earlier step only. It makes no assessment of the prover’s ability.

Take the set Z of the [original prose argument](../cases/741-basis.md). Index from 0 below. Put $t_i=100^i$, $\ell_i=550t_i$, $b_i=1100t_i+i+1$ and $c_i=1000t_i$. Starting with all natural numbers retain only $c_i$ in each interval $[\ell_i,b_i]$. The crucial inference in the original construction is

$$
P_i(A):\quad x,y∈A,\quad 1100t_i≤x+y≤1100t_i+i
\quad\Longrightarrow\quad x=c_i\ \lor\ y=c_i .
$$

Here x and y are universally quantified. If both colour self-sumsets have bounded gaps, choose i greater than both gap bounds. Each colour must have a self-sum in this interval. By $P_i$ this forces both to contain $c_i$, contradicting disjointness. Being able to use one particular $P_i$ bears on the ability to prove the final conclusion in full, but the two are inequivalent.

Fix $n≥1$. Allow the original record to be $Z_*$, the unchanged Z, or one of the following n alternatives.

$$
Z_j=Z∪\{\ell_j\},\qquad 0≤j<n.
$$

**These additions are a thought experiment in this study.** I claim neither that the authors added such a number nor that the public repository ever lost track of its identity. Mathematically they are distinct witnesses satisfying the following assertions.

> **T13a.** Each candidate set A satisfies $A+A=\mathbb N$ and admits no bipartition with bounded gaps in both colour self-sumsets. Yet each admits a bipartition in which both self-sumsets have natural density 1. For each $i<n$, $P_i(A)$ holds if and only if A differs from $Z_i$.

**Proof.** The original Z already has full self-sum coverage and summands are only added. The original colouring modulo 8 gives both self-sumsets natural density 1. Colour the new element by the same residue rule. Each self-sumset contains the corresponding old one and the prefix proportion remains at most 1. Simultaneous bounded gaps are ruled out directly by the forcing inferences still available on infinitely many scales, or by the proved finite supplementation lemma.

If $A≠Z_i$ then $c_i$ is still the sole element in interval i. In a self-sum meeting the condition, at least one term reaches $\ell_i$ and both are at most $b_i$, validating the inference. If $A=Z_i$ take $x=y=\ell_i$. The sum is precisely $1100t_i$, with neither term equal to $c_i$. Step i is genuinely false. Deleting this step still leaves enough to complete the entire proof.

**Result.** All candidates can witness G, none is a counterexample for N or L and all admit a good partition for positive upper density. They give the same existence assertion, with pairwise definitionally equal corresponding proof values in Lean. Even knowing all these mathematical facts, someone unaware of which original construction arrived still cannot unconditionally hand readers any preselected named $P_i$ as a lemma.

## 2 How detailed must a record be to identify just one usable step?

After delivery the reader provides $Q⊆\{0,\ldots,n-1\}$ with $|Q|≥r$. For example, only scales compatible with the reader’s own interval restrictions and other conditions may be usable. The editor must answer with one i from the set and the correct truth value of $P_i$. A stricter request might demand an i for which $P_i$ really holds. Take $2≤r≤n$ below. The minimum cost is the same for the two tasks. Assume that all assurances in valid records are true and that the recipient knows the rules. Count only the possible record values, excluding time to determine them, cost of trust and bit length.

> **T13b.** With freely designed summaries the necessary and sufficient number of distinguishable values is
> $$
> k=\left\lceil\frac{n}{r-1}\right\rceil
> $$
> If only exact answers on preselected $P_i$ may be saved, at least $n-r+1$ items must be retained, giving exactly $n-r+2$ possible record values at that minimum.

**Lower bound.** If one value represents r distinct augmented versions, readers may submit their r corresponding scales. Each step fails for one of the versions and holds for the others. No question admits a uniform answer, even a negative one. Thus a value represents at most $r-1$ augmented versions. The unchanged original does not count towards the limit.

**Attainment.** Partition the n scales into k groups each of size at most $r-1$. Record the group containing the version whose step should be avoided. Assign the unchanged original to any prearranged group. Every Q contains an i outside that group. Choose such an i and supply the general reason for $P_i$.

**Saving only answers to original questions.** Suppose the truth values of steps in J are stored. A false value identifies the position of the addition. When all are true any unstored step may fail, or the original may be unmodified. Thus fewer than r steps may remain unstored. Conversely, at that bound at least one step can always be identified as true. The retained J admits $|J|+1$ possible answer tables. One has all entries true and each of the other $|J|$ tables has exactly one false entry.

**Boundary cases.** At $r=1$ one must be able to answer about each specified step. Allowing no as an answer requires distinguishing all $n+1$ records. Insisting on a true step makes a singleton request impossible for a corresponding augmented version. For $r>n$ no request is possible. For $n=0$ no step is available to ask about. The preceding interpretation of the formula cannot be applied directly to these three cases.

## 3 The difference can be arbitrarily large

Put $n=2h$ and $r=h+1$. One inspectable additional record need distinguish only two classes. Return 0 if the only potentially impaired inference lies in the first half and 1 for the second half. Assign 0 by convention to the unchanged version. Selecting one proposed step from the other half gives a genuine usable inference.

If only answers to preselected original steps may be recorded, at least h items are needed, corresponding to $h+1$ distinguishable cases. At $h=100$ the schemes require 2 and 101 values respectively. With fixed-length lossless encoding this means 1 bit and 7 bits. Recording 100 propositions must not be confused with 100 incompressible bits. As h grows arbitrarily large the second bit requirement is unbounded.

**Why this is consistent with [T12b](12-signed.md).** “Which group contains the impaired step?” is a newly designed judgement, distinct from any one $P_i$ except in small degenerate cases. Each row in the original table has at most one false item, making it majority-closed. For fixed Q, under retention of original answers alone, every sufficient J indeed contains a single column useful for that Q. A different Q may require a different column. A new judgement, however, can make a single record serve all Q. Adding it to the questions available for advance recording requires recalculation of the information cost for that new question set.

**Strongest objection.** Knowing that at most one step in Q is defective already lets the reader prove that some step works. Why require even one bit? If the next step needs only an existential quantifier this objection succeeds. Readers may argue by cases over candidates or retain a conditional instruction parameterised by the actual set. If instead they must name a concrete scale in advance, with the step really usable for the original example in hand and no later inspection of the object, the same reported i would fail on $Z_i$. Classical choice can select a step for each object. It cannot add the untransmitted identity of the original object to the input.

## 4 Interpreting information as epistemic responsibility

**The bit cannot vouch for itself.** An unchecked bit may be mislabelled. What suffices is a warranted grouping statement accompanied by the general proof, with an entrusted party assuring that the statement really concerns the object delivered. If this assurance is withdrawn, return that condition to unknown status. The numerical result gives distinctions indispensable when those assurances are trustworthy. No degree of epistemic reliability follows from a bit count alone.

**Novelty is limited to the combination and application.** The limit on mutually incompatible candidates sharing a label uses a covering argument in one-shot communication and has a direct methodological connection with [hypergraph coding](https://doi.org/10.1109/JSAIT.2022.3232222). Here compatibility is instantiated by whether step i in an actual proof remains valid for the original witness. The construction keeps even the full table of four mathematical uses unchanged. It rules out the claim that recording final uses already records every reusable original step. It does not show that public problem libraries ordinarily promise this service or that every bit is worth preserving in practice.

**Checkable evidence**

- The declaration family in [Scales.lean](../TP01/verification/Scales.lean) checks the complete additive basis property, the bounded-gaps obstruction and step_iff for arbitrary finite n.
- In [ScaleCost.lean](../TP01/replay/profiles/ScaleCost.lean), good_iff, capacity, raw_iff, raw_capacity, raw_count and separation check costs of arbitrary summaries and exact original columns. Good requires a determinate truth value. The sufficiency argument actually supplies a true inference.
- In [ScaleRecords.lean](../TP01/replay/profiles/ScaleRecords.lean), same_profile, equal_values, no_named_step and no_menu_from_value respectively check unchanged use profiles, equality of existential proof values, impossibility of a uniform answer on a specified step and impossibility of guaranteeing an answer to a choice request given only that value. The last allows the proof value to be mapped into any ordinary data type.
- [Small-scale cross-checks](../TP01/verification/scales.py) enumerate all partitions and fixed-column choices directly for $n=1$ through 8. For scales 0 and 1 they also enumerate all unordered representations of each relevant integer in the original and both augmented versions. See [results](../TP01/verification/scales-results.json). Analytical and machine proofs support the general conclusions.
