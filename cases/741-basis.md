---
id: TP01-C741-B
type: evidence-audit-and-theorem
subject: "Do the original wording, formula, witness and account of the branches each match?"
evidence: [reproductions of the printed pages, links embedded in the PDF, versioned proof files, integer derivations in this study]
status: "Credit for the two known constructions belongs to their authors. The cutoff conditions and negative controls are derived here. Lean checks the integer arguments."
related: [TP01-C741, TP01-C741-X, TP01-T1]
---

# Evidence for a conclusion may leave the workings of the original proof unexplained

## 1 The second question in the same text

After the question on positive density, [Erdős 1994, p. 263, §1.5](https://pea.lib.pte.hu/server/api/core/bitstreams/1976b9df-4842-4a0e-b726-fb8c3ebc599d/content#page=117) also asks whether there is an additive basis of order two such that no bipartition makes both colour self-sumsets have bounded gaps. Write $H(Y)$ for $∃p∀n,\ Y∩[n,n+p]≠∅$. The first question asks whether one can always find such a partition, the second whether there is a set that cannot be so partitioned. The outer questions have opposite orientations.

The following distinctions concern what each piece of evidence can warrant.

| Source | What can be read off directly | Role in reconstructing the written argument |
|---|---|---|
| [Tsoukalas et al., arXiv v2, pp. 37–38](https://arxiv.org/pdf/2605.22763v2#page=37) | At scale $100^k$, retain just one special number inside the interval and use two methods to represent n | Identifies the main construction. The cutoff is only informally described. |
| [Target of the link embedded on p. 38, at a fixed APN commit](https://github.com/google-deepmind/alphaproof-nexus-results/blob/0647711a71183c1ea492ad60860776617ce1ea88/APNOutputs/ErdosProblems/erdos_12.parts.ii.lean#L762-L771) | The problem is 12(ii). It quantifies over a real exponent and concerns counts of elements of sets. | Does not allow reconstruction of 741(ii). |
| [File named for 741(ii) at the same APN commit](https://github.com/google-deepmind/alphaproof-nexus-results/blob/0647711a71183c1ea492ad60860776617ce1ea88/APNOutputs/ErdosProblems/erdos_741.parts.ii.lean#L625-L645) | The conclusion concerns an additive basis and bounded gaps. It uses cassels_set obtained by choice. | Its [finite-state extension](https://github.com/google-deepmind/alphaproof-nexus-results/blob/0647711a71183c1ea492ad60860776617ce1ea88/APNOutputs/ErdosProblems/erdos_741.parts.ii.lean#L211-L235) can prove the existential claim. The name alone does not identify the cutoff in the $100^k$ construction. |
| [Lines 1465–1526](https://github.com/mo271/formal-conjectures/blob/486bc8afae062b6711cd16d3466d651ee2880a52/FormalConjectures/ErdosProblems/741.lean#L1465-L1526) and [1588–1612](https://github.com/mo271/formal-conjectures/blob/486bc8afae062b6711cd16d3466d651ee2880a52/FormalConjectures/ErdosProblems/741.lean#L1588-L1612) of the mo271 commit | Specifies scale, interval, special number and cutoff, with control over the previous right endpoint | Enables reconstruction of this branch calculation. Finding a choice in a file does not yet establish that the authors used it when writing the paper. |

[Erdős Problems AI](https://erdosproblems.ai/wiki/library/additive_combinatorics/tsoukalas_2026_advancing_mathematics_research_ai_driven_formal_proof_search/erdos_741_ii) has already documented the link error individually. Here I extracted the links independently from the annotation objects of the v2 PDF and mapped the mutable main paths to specified commits. I draw no inference from a wrong link to a mathematical error, author misconduct or the presence of the same problem in a journal version.

## 2 What if the “upper half” begins exactly at the midpoint?

**The construction in the source.** Starting with $k=1$, put $P=100^k$ and delete every element of the closed integer interval
$$
 [a_k,b_k]=[11P/2,11P+k]
$$
except $x_k=10P$. Call the remaining set Z. Outside the interval use $0+n$. Inside, consider

- method H, using $\lfloor n/2\rfloor+\lceil n/2\rceil$,
- method X, using $x_k+(n-x_k)$.

**An objection developed here.** The first interval is $[550,1101]$ and 900 lies above its midpoint. Switching to method X at the midpoint would require writing 900 as 1000 plus a negative integer. Method H gives $450+450$ with both terms in Z. [The declaration centered_counterexample in ZoneRatio.lean](../TP01/verification/ZoneRatio.lean) checks these four facts. This tests one precise interpretation of a division at the midpoint. In ordinary language, a reference to two parts might only indicate their order. The evidence does not show that the authors intended to prescribe the midpoint.

A further mistake is possible. A remainder below the left endpoint of the current interval may still fall in an earlier deleted interval. At $k=2$, for example, method X on $n=101101$ leaves 1101, precisely the deleted right endpoint of the first interval.

## 3 The exact range of monotone cutoffs

Set $p_1=0$ and, for $k≥2$, put $p_k=b_{k-1}+1$. Define $l_k=x_k+p_k-1$ and $h_k=2a_k-1$. Let G be any downward-closed predicate on integers, so that G holding at y and $n≤y$ imply G at n. Use method H when G holds and method X otherwise.

> **Cutoff theorem.** The prescribed branches give valid representations throughout $[a_k,b_k]$ if and only if $G(l_k)$ holds and $G(h_k)$ fails. In particular, for $G(n)$ given by $n<C_k$, the exact condition is
> $$
> x_k+p_k≤C_k≤2a_k-1 .
> $$

**Necessity.** At stage one method X at $l_1=999$ would require a negative number. At every later $l_k$ it leaves $b_{k-1}$, which is absent from Z. Conversely, at $h_k$ the larger half under method H is $a_k$, also absent from Z. Both test points lie within the current interval.

**Sufficiency.** Monotonicity ensures that all numbers sent to method H are below $h_k$ and all sent to method X exceed $l_k$. Both summands in the former case and the remainder after subtraction of $x_k$ in the latter lie in $[p_k,a_k)$. This interval avoids both earlier and current deletions. The special number $x_k$ itself belongs to Z. See exact_rule, exact_cut, recorded_cut, midpoint_fails and basis in [Zone.lean](../TP01/verification/Zone.lean).

**A common ratio.** Use method H when $n<\alpha P$. Write the rational ratio as $\alpha=q/(100p)$ for nonnegative integers $p,q$ with $p>0$. Validity at all stages is equivalent to
$$
\boxed{\quad 10.1101<\alpha≤10.99 \quad}.
$$
The lower boundary comes from the failure point $101101/10000$ at stage 2 and is excluded. Stage 1 gives the inclusive upper boundary $1099/100$. For $k≥2$ we have $l_k/P=10.11+(k-1)/100^k$, whose last term decreases from $k=2$ onwards. The quantity $h_k/P=11-1/100^k$ increases. It remains to check the lower bound at the first stage separately. Lean expresses the conditions in [ZoneRatio.lean](../TP01/verification/ZoneRatio.lean) as $101101p<100q$ and $q≤1099p$, without floating-point approximation. The value 10.5 used by mo271 works. So does 10.6.

**The remaining gap argument.** For any sum in $[11P,11P+k]$ the larger summand must belong to the hollowed-out interval and hence equal $x_k$. If both colour self-sumsets have bounded gaps, take k larger than both bounds. Both colours would have to contain $x_k$, contradicting disjointness. The argument even works for any two disjoint subsets.

## 4 A different transfer from the printed problem to the problem library

In [the preprint by Alexeev, Putterman, Sawhney, Sellke and Valiant, v2, pp. 4–5](https://arxiv.org/pdf/2603.29961v2#page=4), Theorem 3.1 uses the set
$$
B=[2,3]∪\bigcup_{j≥0}
\left(\{4Q\}∪[5Q,6Q-1]∪[10Q-1,15Q]\right),\quad Q=5^j .
$$
Lemma 3.2 ensures that $B+B$ covers every integer from 4 onwards. If the library requires the twofold sum of $A∪\{0\}$ to cover all natural numbers, simply taking $A=B$ still misses 1. The definition of additive basis in use must be specified. The following bridge transfers the existence claim. Attribution of the model’s contribution to generation is limited to [the authors’ account](https://arxiv.org/abs/2603.29961v2). Private run logs have not been checked.

**Finite supplementation lemma.** Let X and T be sets of natural numbers with every element of X above N in T. If $X+X$ has bounded gaps, so does $T+T$.

*Proof.* Let p witness $H(X+X)$. First take a sum at least $2N+1$ and choose a summand e larger than N, so $e∈T$. Given n, choose a sum in $X+X$ within $[n+2N+1,n+2N+1+p]$. At least one term exceeds N. If both do, use the original sum. Otherwise replace the small term by e. The resulting sum is at least n and at most $n+2N+1+p+e$. ∎

Adjoin $[0,4]$ to B to obtain $B^+$. Now every natural number is representable. If $B^+$ had two disjoint subsets whose self-sumsets both had bounded gaps, intersecting each with B would preserve that property by the lemma and defeat the original obstruction. The source speaks of partitions. If two disjoint subsets do not exhaust B, distribute the remaining elements arbitrarily. Existing bounds on gaps will be preserved. The **existence** judgements therefore transfer among the versions requiring coverage of all sufficiently large numbers, coverage after adjoining 0, and full coverage. This establishes neither literal equality of sets nor use of that witness in the original file.

The declarations eventual_iff, zero_iff and two_examples in [FiniteTransfer.lean](../TP01/verification/FiniteTransfer.lean) check these points. [Bases.lean](../TP01/verification/Bases.lean) separately reconstructs the coverage and gap arguments for B from the original intervals and checks excludes_one.

## 5 Why do both existing concrete witnesses fall short?

If X itself has strictly positive lower density, colour elements alternately by their ranks in its increasing enumeration. In any prefix the colour counts differ by at most 1. Retaining just the sums $x+x$ shows that both colour self-sumsets have positive lower density. This inference depends on allowing repeated summands.

If a set contains every interval $[ag^j,(a+1)g^j)$ with integer $g≥2$, choose $(a+1)g^j≤n<(a+1)g^{j+1}$ for each sufficiently large n. Then $c(n)≥g^j>n/((a+1)g)$. For Z take $a=1,g=100$. For B and $B^+$ take $a=g=5$. [Rank.lean](../TP01/verification/Rank.lean) and [Bases.lean](../TP01/verification/Bases.lean) check this negative control step by step.

| Fixed object | Self-sumset covers all natural numbers | Rules out bounded gaps for both colour self-sumsets | Rules out positive lower density for both colour self-sumsets |
|---|---|---|---|
| Z | Yes | Yes | No |
| $B^+$ | Yes | Yes | No |
| [The set A of construction X in this study](741-exact.md) | Yes | Yes | Yes |

The first two property columns agree across the rows. The third varies. No lower density has been inferred from the target type of cassels_set obtained by choice in the APN file.

## 6 Epistemological conclusion

Four services can be requested separately. A reader may seek a reliable answer, a usable witness, a reconstruction of a particular proof or an account of the actual process of discovery. Even with agreement on the answer, the evidence for each of the last three demands can come apart. Reconstructing the argument with 10.6 verifies a sound inference. It does not entitle us to describe 10.6 as the branch in mo271’s file. The witness $B^+$ meets the strong coverage specification as it stands, but saying that the B of the original text already contains 1 would mislead a checker. Inspecting these distinctions one at a time gives more definite conditions for refutation than the single question “Is the model explainable?”
