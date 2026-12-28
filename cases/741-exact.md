---
id: TP01-C741-X
type: theorem-with-proof
subject: "Which claims can the same set support in the density and bounded-gaps versions?"
status: "Construction in this study. Core universal claims rechecked with Lean 4.27.0 and 4.33.1. No external peer review or priority claim."
prerequisites: [TP01-C741-L]
related: [TP01-C741, TP01-C741-B, TP01-C741-W, TP01-C741-S]
keywords: [epistemology of mathematics, semantic transfer, witnesses, dependence, additive bases, sparse sumsets, density]
---

# One set gives complete coverage and obstructs positive lower density for both colours

## 1. What follows from combining two pieces of existence evidence?

Count the natural numbers from 0 and allow the same element twice. Write $c_E(n)=|E∩[0,n)|$ and let $\ell(E),u(E)$ be respectively the limit inferior and superior of $c_E(n)/n$. Here A is a complete additive basis of order two if $A+A=\mathbb N$. This is stronger than requiring a representation only for all sufficiently large numbers.

> **Theorem X, also denoted W\*.** There exists $A⊆\mathbb N$ such that $A+A=\mathbb N$ and, for any two disjoint subsets $T,O⊆A$,
> $$
> \ell(T+T)=0\quad\text{or}\quad\ell(O+O)=0. \tag{1}
> $$
> One can also specify a partition $A=R⊔B'$ for which all three sets $A,R+R,B'+B'$ have lower density 0 and upper density 1.

There are three distinct uses.

- For any property P satisfying $P(\mathbb N)$ and $∀Y(P(Y)⇒\ell(Y)>0)$, **the same A** refutes the assertion that if the parent self-sumset has P, the parent admits a partition into two colours whose self-sumsets both have P. Examples include positive natural density and positive lower density. The order is $∃A∀P$.
- If Y meets every closed integer interval of length $p+1$, every prefix of length n contains at least $\lfloor n/(p+1)\rfloor$ elements of Y. Thus (1) also witnesses the existence required by the bounded-gaps question. Its outer quantifier differs from that of part (i). Here the answer is yes.
- With the specified R and B', both colour self-sumsets have positive upper density, but neither positive lower density nor positive natural density. This compares definitions with parent and partition held fixed. The **general affirmative claim** for upper density requires a separate proof. It cannot follow from this single successful partition.

**Scope and attribution.** [Pauzner’s proof](https://github.com/ilpauzner/formal-conjectures/blob/aa88a549a5c17fce7cc97aef62949ebab69e2fb9/FormalConjectures/ErdosProblems/741.lean#L185-L415) supplies the basic method of special numbers, selection configurations, digit labels and successive rescaling. His proof concerns positive lower density. For the coexistence of large difference sets and small sumsets see [the Haight–Ruzsa method and Nathanson’s exposition](https://arxiv.org/abs/1604.03015). [Bloom’s notes](https://www.thomasbloom.org/notes/sumdifferences.html) also give the seed modulo 7. I claim no discovery of these ingredients. I use them below for a simultaneous witness, addressing borrowing, exceptional digits and configuration boundaries as required for complete coverage. The question of near coverage in [W](741-common.md) motivated the argument, which can be read independently and does not use W as a mathematical premise.

## 2. Finding a suitable set of positions

Fix a stage $k=1,2,\ldots$ and let $r=6k,m=7^r$. Let U be the integers in $[0,m)$ whose r base-7 digits all belong to $\{0,1,3\}$, with leading zeros allowed. It has three properties.

1. The differences $U-U$ cover every residue modulo m. The least significant digit difference can take the values $-3,-2,\ldots,3$. For any integer z choose the difference congruent to z modulo 7, subtract it, divide by 7 and recurse on the resulting signed integer. These successive subtractions and divisions handle borrowing.
2. The ordinary integer sums $U+U$ take at most $6^r$ values. The digit sums can only be $0,1,2,3,4,6$ and there are no carries. Since $2·6^6≤7^6$ and $k≤2^k$, we have $k\,|U+U|≤m$.
3. Cover all residues modulo m by two sets J and K, allowing overlap. One set must meet every $z-U$. For if J misses an entire block $z-U$, K contains that block. By property 1, $z-U$ meets every $w-U$. Thus K meets every block.

Call J admissible when it meets every $z-U$. It satisfies $J+U=\mathbb Z/m\mathbb Z$. This argument uses the ordinary cyclic group. It does not identify digitwise vector addition with integer addition. For digit induction, intersections of arbitrary pairs of blocks and the two-colour conclusion, see [Seven.lean](../TP01/replay/exact/Seven.lean).

## 3. Complete definition of the set

Begin with $[0,16)$ and set $M_1=16$. Write $M=M_k$ at the start of stage k. In addition to r, m and U from the preceding section, define

$$
d=2m^2,\quad B=8m^3,\quad Q=B^{d+1},\quad
L=4MQ,\quad D=4mL,\quad P=mD,\quad S_0=10mP.
$$

Add three groups of numbers first.

| Group | Numbers added to A |
|---|---|
| Consecutive interval I | $[M,L)$ |
| Multiples J₀ in the transition interval | Every multiple of Q in $[M,S_0)$ |
| Special numbers | $h_{j,v}=(m+j)D+B^{\tau(j,v)}$ where $0≤j<m,\ 0≤v<2m$ |

Here $\tau$ is a fixed bijection from all pairs $(j,v)$ to $1,\ldots,d$. Since $B^\tau<Q<D$, the special numbers are distinct and lie in $[P,2P)$. Each j indexes one group of $2m$ special numbers.

Enumerate all configurations. A configuration consists of an admissible set J of group indices and, for each $j∈J$, a choice of m special numbers with distinct labels $0,\ldots,m-1$. The program retains an unused numbering table also for unselected groups and may therefore enumerate equivalent configurations repeatedly. This does not affect the proof. Let R be the number of configurations. Configuration i uses $[S_i,S_{i+1})$, with $S_{i+1}=4mS_i$ for $0≤i<R$. Put $M_{k+1}=S_R$. For a single configuration abbreviate $S=S_i,T=S_{i+1}$.

Define $a_{\tau(j,v)}$ to be the label of a selected special number and zero otherwise. Write $x_t=\lfloor x/B^t\rfloor\bmod B$ and set
$$
\phi(x)=x_0+\sum_{t=1}^d a_t x_t\pmod m.
$$
If $w_t<B-1$ for all $1≤t≤d$, say that w has no maximal higher digit. Otherwise it has a maximal higher digit.

Finally, for each configuration add all the following integers w. Call their set W for this configuration.

$$
\begin{aligned}
&S≤w+2P,\qquad w<T,\\
&\exists u∈U,\ 0≤b,x<D,\qquad (w+b)\bmod P=uD+x,\\
&\text{if no higher digit is maximal, then }\phi(w)=0 .
\end{aligned}\tag{2}
$$

A maximal higher digit removes the last restriction. The offset b allows w to move forward by less than D, hence w itself can lie to the left of the usual short interval. Every W stays within the stage because $S_0-2P>M$. It may cross boundaries of adjacent configurations within the stage. Each stage uses its own parameters. Moduli from different stages are never interchanged.

## 4. Proof of complete coverage

Use addition of 0 on the initial interval and likewise $0+n$ for $M≤n<L$ in the current stage. For $L≤n<S_0$ write $n-M=aQ+t$, with $0≤t<Q$. Then $aQ≥M$ and $M+t<L$, so $n=aQ+(M+t)∈J_0+I$.

For any $S≤n<T$ in a configuration block, write $n\bmod P=zD+x$ with $0≤x<D$. By admissibility of J take $j∈J,u∈U$ with $j+u≡z\pmod m$. In group j take the special number h labelled $\phi(n)$. Put $w=n-h$. Then $w≥0$, $w+2P≥S$ and $w<T$. Set $b=B^\tau$. Thus $b<D$ and
$$
(w+b)\bmod P=(n-(m+j)D)\bmod P=uD+x.
$$
If w has a maximal higher digit, all of (2) holds. Otherwise $Q\mid D$ and the absence of a carry on adding 1 in position $\tau$ give
$$
\phi(n)=\phi(h+w)=\phi(w)+\phi(n)\pmod m .
$$
Cancellation yields $\phi(w)=0$. Hence every n belongs to $A+A$. Admitting maximal digits is the price of exact coverage. The next section bounds its cost.

## 5. Why sparsity survives partition

Partition A arbitrarily into two colours. Of the $2m$ special numbers in each group, at least m have one colour. Let the red and blue index sets record the groups reaching m for the corresponding colour. Together they cover all group indices. By §2 one index set is admissible. Thus some configuration in the enumeration has all its selected special numbers in one colour. Write E for the opposite colour. Consider the following cutoff (X here denotes a number).
$$
 X=2mS=T/2 .
$$

We have $P\mid X,Q\mid X$ and $X+2P≤T$. Consequently even if the next configuration extends two periods backwards it cannot contribute to a sum below X. All summands are nonnegative. An $e∈E$ with $e<X$ either belongs to the current W or is below S. The latter class includes all earlier candidates below L, preceding sets W, $J_0$ and unselected special numbers. Since $0∈U$ and $L<D$, numbers below L satisfy the second line of (2). Earlier sets W within this stage satisfy the same line because U, D and P are common to the stage.

Cover all possible sums by the following four bounds, allowing overlap.

| Origin of summands | Upper bound on count | Reason |
|---|---:|---|
| Both below S | $2S=X/m$ | The sum is less than $2S$. |
| Both satisfy the second line of (2) | $4|U+U|X/m$ | Modulo P they fall in at most $|U+U|$ windows of length $4D$. |
| Current W with a multiple or unselected special number, W term with no maximal higher digit | $X/m$ | The output satisfies $\phi=0$. |
| As above, W term with a maximal higher digit | $2dX/B$ | At least one higher digit of the output is 0 or $B-1$. |

**Second bound.** Two admissible positions correspond to $uD+x-b$ and $vD+y-c$. The offset $x+y-b-c$ lies strictly between $-2D$ and $2D$. Even across a period boundary at most $4D$ candidate residues occur modulo P in a window. The quantity needed here is $|U+U|$. A crude replacement by $|U|^2$ would lose the required asymptotic saving.

**Third bound.** Adding a multiple of Q leaves the relevant digits unchanged. Adding an unselected special number when no higher digit is maximal increments only a position with coefficient zero. In each aligned block of B consecutive numbers with fixed higher digits, exactly $B/m$ choices of the low digit give $\phi=0$. Equivalently, the code proves that among numbers satisfying the zero condition, the quotient $\lfloor n/m\rfloor$ determines the remainder.

**Fourth bound.** Fix a higher digit already equal to $B-1$. Adding a multiple of Q leaves it unchanged. If one then adds $B^\tau$, that digit either keeps its value or becomes zero. This argument allows cascading carries. Since $Q\mid X$, in $[0,X)$ each value of a fixed higher digit occurs exactly $X/B$ times. A union bound over d higher digits counts the outputs themselves, with no further factor for the number of special numbers.

Therefore
$$
\frac{c_{E+E}(X)}{X}
 ≤\frac{5}{2m}+4(6/7)^{6k}≤\frac7k. \tag{3}
$$

At every stage at least one colour satisfies (3), so some fixed colour satisfies it at infinitely many stages and the corresponding cutoffs X tend to infinity. If T and O are merely disjoint, apply the result to $O⊔(A\setminus O)$ and use $T⊆A\setminus O$. This proves (1).

## 6. Preserving the very same object down to the partition

Let R be the union of all intervals I at odd stages and let $B'=A\setminus R$. At each stage the colour containing all of I has a self-sumset covering at least $[2M,L)$, by adding the fixed M to another element of I. Below L the other colour can use only numbers less than M. Its self-sumset therefore contains at most $2M$ numbers below L. Since $L/M=4Q$ tends to infinity, both colours have lower density 0 and upper density 1 in the sense at issue here, namely the densities of their **self-sumsets**.

A itself also has upper density 1. If it had strictly positive lower density, colour elements alternately in order of appearance. Each colour’s prefix count would differ from half the original count by at most 1. Adding each element to itself would give both colour self-sumsets positive lower density, contradicting (1). Thus A has lower density 0.

## 7. Evidence and points open to challenge

**Direct interface to the same object.** Lines 53–66 of [FCAPI](../TP01/replay/FCAPI.lean) define `TP01.Interfaces.X` as an abbreviation for `TP01.Exact.CounterexampleA`. The theorem `X_selfsum` proves `X+X=Set.univ`. For any two disjoint subsets, `X_forces_zero` gives lower density zero for at least one self-sumset. The theorem `X_partition` specialises this to the case covering X, and `X_oscillates` concerns the lower and upper densities of X itself. See the [itemised output](../TP01/evidence/extensions.txt) and [direct comparison of the constructions](741-separation.md).

| Claim in the prose | Verification |
|---|---|
| Source fragments, adaptations and configuration choices | [construct.py](../TP01/replay/exact/construct.py) generates Design. Obtain the original by revision and hash. |
| Transitions across stages and representations of individual integers | [StageX](../TP01/replay/exact/StageX.lean), [AllX](../TP01/replay/exact/AllX.lean) |
| Sums of two positions, traces of maximal digits after addition and their counts | [LightX](../TP01/replay/exact/LightX.lean), [DigitX](../TP01/replay/exact/DigitX.lean), [CountX](../TP01/replay/exact/CountX.lean) |
| Exhaustion of cases, zero condition and overall upper bound | [ClassifyX](../TP01/replay/exact/ClassifyX.lean), [FiberX](../TP01/replay/exact/FiberX.lean), [EstimateX](../TP01/replay/exact/EstimateX.lean) |
| A fixed colour, real limit inferior, general properties and bounded gaps | [ExactX](../TP01/replay/exact/ExactX.lean), [ConsequencesX](../TP01/replay/exact/ConsequencesX.lean) |
| Limits for the fixed partition and parent set | [OscillateX](../TP01/replay/exact/OscillateX.lean), [ProfileX](../TP01/replay/exact/ProfileX.lean) |

Code indices k start at 0. Stage k in the prose corresponds to k−1 in the code. Each stage is finite but the cardinalities grow extremely rapidly. I did not actually enumerate these stages. No finite sampling is needed to infer the infinite conclusions. Lean checks the code statements. Interpretation of the original problem depends on whether summands may repeat, whether zero is allowed and which sets the lower and upper densities concern, among other conditions. These results have not undergone external review.

**Relevance to the research question.** Two separately true existence claims do not guarantee realisation by a single object. Here we have additional evidence for simultaneous realisation. Section 6 also fixes the partition, holds other factors constant and varies only the density definition. This locates the disagreement in what readers may infer from the same sentence, without conjecturing what happened inside any model. See also the [limitations of existing evidence for bounded gaps](741-basis.md).
