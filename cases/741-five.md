---
id: TP01-C741-FIVE
type: theorem-with-proof
subject: "Exactly which counterexample roles can a complete additive basis play?"
status: "Classification theorem checked in Lean 4.27, connected to SandorA from the complete APN file and the pinned database definitions"
related: [TP01-C741-X, TP01-C741-B, TP01-C741-S, TP01-T10]
keywords: [additive bases, epistemic dependence, witness reuse, actual cases, natural density, lower density, bounded gaps]
---

# What can a single additive basis refute? Exactly five patterns

## 1. Fix the object and vary what the reader wants to do with it

Take $\mathbb N=\{0,1,\ldots\}$ and allow repeated summands in binary sums. Consider only complete bases of order two with $A+A=\mathbb N$. Write $D(Y)$ for existence and positivity of natural density, $L_+(Y)$ for positive lower density and $H(Y)$ for bounded gaps, i.e. some fixed p makes every closed integer interval $[n,n+p]$ meet Y. Put
$$
F(P,A)\quad\Longleftrightarrow\quad
\forall T,O\subseteq\mathbb N,\quad A=T\sqcup O
\Longrightarrow \neg(P(T+T)\land P(O+O)).
$$

Write $N=F(D,A)$, $L=F(L_+,A)$ and $G=F(H,A)$. Here 1 means that this A rules out the corresponding good partition. The question is **which proofs this construction can serve**. Such an A gives no to the relevant universal question in 741(i) and yes to part (ii) when it asks for such an A.

> **Five-pattern theorem.** A triple of truth values $(n,l,g)$ can be realised on a single complete additive basis of order two if and only if
> $$
> l\Longrightarrow (n\land g).
> $$

**Necessity.** Positive natural density and bounded gaps each imply positive lower density. A partition with both self-sumsets satisfying either one of those conditions therefore gives a partition with both self-sumsets of positive lower density. Take the contrapositive. Retain the premise about the parent self-sumset in the scope. Without positive natural density of that self-sumset the inference cannot certify a counterexample to the original natural-density reading.

**Sufficiency.** Exactly five rows remain logically possible. A concrete construction realises each. The proof does not presuppose that candidate truth assignments are mathematical facts.

| Particular A | N | L | G | Additional cross-check for this object |
|---|---:|---:|---:|---|
| $\mathbb N$ | 0 | 0 | 0 | A colouring modulo 8 makes both self-sumsets contain every integer from 8 onwards. |
| S | 1 | 0 | 0 | Each colour self-sumset can contain a full residue class modulo 4. |
| Z | 0 | 0 | 1 | Both colour self-sumsets can have natural density 1. |
| B⁺ | 1 | 0 | 1 | In every partition at least one colour self-sumset has gaps proportional to their location. |
| X | 1 | 1 | 1 | Constructed here. For any two disjoint subsets, at least one self-sumset has lower density 0. |

Upper density has no obstruction column because the [general upper-density theorem](https://github.com/google-deepmind/formal-conjectures/blob/9d492049e42167b0d2fd58a9e91da3bf160172b5/FormalConjectures/ErdosProblems/741.lean#L228-L238) provides a good partition for all these A. This additional fact helps when using a four-item list. The five-row theorem itself does not depend on it.

## 2. The first and third rows use the same colouring modulo 8

Make residues $\{0,1,3,4\}$ red and $\{2,5,6,7\}$ blue. Within each group, pairwise sums cover every residue modulo 8. Given $n≥8$ and a colour, choose a number $0≤a<8$ of that colour such that $n-a$ has the same colour. This proves the first row.

[The definition of Z and its use for the bounded-gaps question](741-basis.md) come from the prose construction in Tsoukalas et al., arXiv:2605.22763v2. Shift the scale indices down by one here and put $t_i=100^i$ for $i≥0$. The deletion intervals are
$$
[a_i,b_i]=[550t_i,1100t_i+i+1],
$$
retaining only $1000t_i$ in each. Put $p_0=0$ and $p_{i+1}=b_i+1$. All of $[p_i,a_i)$ lies in Z, with $p_i≤13t_i$.

**Both colour self-sumsets cover $[p_i+8,2a_i-20)$.** If $n<a_i$ use the representation for the whole of ℕ with $a<8$. The remainder belongs to $[p_i,a_i)$. If $a_i≤n<2a_i-20$, first choose a same-colour residue r compatible with $n\bmod8$ and put
$$
x=8\lfloor n/16\rfloor+r,\qquad y=n-x .
$$
Both terms are within 8 of $n/2$, so they lie in $[p_i,a_i)$ and have the same colour. The margin at the boundary is deliberate. Reachability of every residue does not imply reachability in every specified short interval.

**The missing proportion tends to zero.** The gap between successive covered intervals has length $i+30$. Initially at most eight numbers may also be missing. Thus below $2a_i-20$ at most $40(i+1)^2$ numbers are missing from a specified colour’s self-sumset. For any $n≥1$ choose i with $t_i≤n<t_{i+1}$. Since $t_{i+1}≤2a_i-20$ and $(i+1)^3≤100^i$, the missing proportion is at most $40/(i+1)$. Hence both self-sumsets have natural density 1. This is perfectly compatible with the proof that every partition leaves at least one colour with arbitrarily long gaps. Gap length and gap length relative to position convey different information.

## 3. The second and fourth rows have different kinds of gaps

**S.** Use [APN’s SandorA](https://github.com/google-deepmind/alphaproof-nexus-results/blob/0647711a71183c1ea492ad60860776617ce1ea88/APNOutputs/ErdosProblems/erdos_741.parts.i.lean#L79-L96). Its self-sumset covers everything. For the natural-density obstruction see [the same file from line 1447](https://github.com/google-deepmind/alphaproof-nexus-results/blob/0647711a71183c1ea492ad60860776617ce1ea88/APNOutputs/ErdosProblems/erdos_741.parts.i.lean#L1447-L1482). Colour the multiples of 4 in this set one colour and everything else the other colour. Both terms in the digit decomposition of $4n$ are 0 modulo 4. The terms in the decomposition of $4n+3$ are 1 and 2 modulo 4. Both self-sumsets have bounded gaps and hence positive lower density. No [finer calculation of the attainable region](741-spectrum.md) is needed.

**B⁺.** Take B from [Alexeev et al., v2, p. 4](https://arxiv.org/pdf/2603.29961v2#page=4) and make a [finite enlargement](741-basis.md) to $B^+=B∪[0,4]$. Full coverage, obstruction to two bounded-gap self-sumsets and admissibility of two positive lower densities have been proved separately. We still need the obstruction to positive natural density. Put $Q=5^i,i≥1$. Every element of $B^+$ satisfies at least one of
$$
x≤3Q,\quad x=4Q,\quad 5Q≤x<6Q,\quad x≥10Q-1 .
$$
If $9Q≤x+y<10Q-1$, inspection of the cases forces one summand to be $4Q$. After adding 0 we must avoid the right endpoint $10Q-1$. For every partition one fixed colour lacks $4Q$ for infinitely many i. Its self-sumset misses all these intervals. If the prefix proportions converged to a positive d, the difference of the counts at their endpoints would be $d(Q-1)+o(Q)$, so could not always vanish. Thus N holds. This uses the original proof’s idea of forcing a designated summand. I check separately the boundary after finite enlargement and the conclusion concerning natural density.

## 4. The fifth row and scope of the evidence

**X.** See the [common witness with complete coverage](741-exact.md). It fills the last cell previously known only to be logically permissible. The construction inherits Pauzner’s staged configuration method and must also guarantee that every natural number is represented. This step does not follow directly from the separately obtained existence theorems.

| Check in this study | Responsibility |
|---|---|
| [Eight.lean](../TP01/verification/Eight.lean), [FullZ.lean](../TP01/replay/profiles/FullZ.lean) | Residues modulo 8, boundaries, counts of omissions for all prefixes, natural density 1 |
| [GapB.lean](../TP01/verification/GapB.lean), [Band125.lean](../TP01/replay/common/Band125.lean) | Conflict between gaps after enlargement and convergence to a positive proportion |
| [Roles.lean](../TP01/replay/profiles/Roles.lean) | Quantifiers of the three uses, necessity, Z, B⁺ and X |
| [Patterns.lean](../TP01/replay/profiles/Patterns.lean) | The full set, a sufficient digit condition modulo 4 and classification taking row two as input |
| [Classification.lean](../TP01/replay/Classification.lean) | Incorporate APN’s SandorA, restate and check the classification using the database definitions |

I rechecked `TP01.Witness.five_FC`. See `APNSandor` and `Classification` in the [extension inventory](../TP01/evidence/extensions.json) and the [output](../TP01/evidence/extensions.txt). Two ones mean two obstructions hold separately. Different uses may require different partitions. For why bounded changes cannot turn the original lower-density set into a complete basis, see [the distance between two witnesses](741-separation.md).

**Epistemological significance.** There is now an actual counterexample to the thesis that two pieces of evidence proving the same existence claim license free interchange of witnesses. Z and B⁺ both settle the bounded-gaps existence question. Only B⁺ can then refute the universal positive-natural-density claim. More strongly, even knowing that B⁺ and X both serve N and G does not make them interchangeable as positive-lower-density counterexamples. This gives [a precise distinction among usable summaries](../method/10-choice.md). It goes beyond entering five possible labels in a simulated table by providing grounds for each truth value. I neither credit the earlier proof authors with these additional comparisons nor claim priority.
