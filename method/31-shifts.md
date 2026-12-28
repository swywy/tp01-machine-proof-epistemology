---
id: TP01-T31
type: theorem-with-proof
subject: "Existence of natural density on the original object of Problem 26 and separation of zero shift"
depends_on: [TP01-T9, TP01-T11]
status: "Lean 4.27.0, original sequence imported after recompiling the APN source"
keywords: [matching the question, upper density, lower density, natural density, strength of evidence, shift]
---

# Can the contents of a file establish what its final theorem omits?

The authors’ object in [Problem 26](../cases/26.md) is `Erdos26.seqA`. Can we discuss **ordinary natural density** for this object? The following result answers yes. Two sequences differing by a single term also show that including zero shift imposes different conditions on reusing the **answer** and reusing the **object**.

## 1 Statements and notation

For a strictly increasing sequence A of positive integers put $M_k(A)=\{t(A_i+k):i,t\in\mathbb N\}$ for nonnegative integer k. Define $\rho_S(n)=|S\cap[0,n)|/n$ for $n>0$. If it converges, write $d(S)$ for ordinary natural density. Call such a sequence with divergent reciprocal sum admissible. Let U denote the object in the supplement. See the [May code](https://github.com/google-deepmind/alphaproof-nexus-results/blob/0647711a71183c1ea492ad60860776617ce1ea88/APNOutputs/ErdosProblems/erdos_26.variants.tenenbaum.lean#L199-L211) for the original definitions and line numbers.

> **T31a.** For every $k\ge0$, $d(M_k(U))$ exists and is at most $19/90$. For $k=0$ the bound $1/9$ works. For each shift $k\le K_i$ already covered by the first i blocks, a rational $D_{k,i}$ calculated from just those blocks gives
> $$
> D_{k,i}\le d(M_k(U))\le D_{k,i}+\frac{1}{9\cdot10^i}.
> $$

“Just those blocks” requires their actual values. In lines 295–303 the source uses `Classical.choose` for a noncomputable definition. The error bound supplies no program for computing the actual block members automatically. Given those members, one direct method enumerates a very large period. No efficiency is claimed.

## 2 From finite counts to convergence

Line 199 of the original defines the step condition `ValidStep`. Index blocks $A_j$ from $j=1$. Write $S_j$ for the cumulative number of terms through that block. The constraints are $K_j\ge10^{j+1} S_j$ and $K_{j-1}<K_j$ with $K_0=S_0=0$. For $k\le K_{j-1}$ some prime $p>10^j$ divides every $x+k$ of the block. The prime may depend on k and j. At line 305, `step_valid` applies these constraints to the specified object.

Let $T_{k,i}$ comprise all multiples arising from the first i shifted blocks and use the period
$$
P_{k,i}=\prod_{j=1}^i\prod_{x\in A_j}(x+k),\qquad
D_{k,i}=\rho_{T_{k,i}}(P_{k,i}).
$$
Every $x>10$ by the divisibility condition at $k=0$ and positivity in the original. When $d\mid P$ we have $d\mid n\iff d\mid n+P$. The initial blocks’ set of multiples therefore has period P. Splitting $[0,n)$ into complete periods gives a difference of at most P between the count and $nD_{k,i}$. See [PeriodRate](../TP01/replay/shifts/PeriodRate.lean) and [ShiftedBlocks](../TP01/replay/shifts/ShiftedBlocks.lean).

When $k\le K_i$ the multiples of any later block $j>i$ contribute at most $n/10^j$ terms in $[1,n]$. This directly uses `card_future_blocks_bound` at line 640 of the original. At line 726, `filter_Union_ge_le_sum` gives the finite bound needed to truncate the infinite union at n. Summation yields
$$
0\le |M_k(U)\cap[0,n)|-|T_{k,i}\cap[0,n)|\le
n/(9\cdot10^i)+1.
$$
The 1 on the right absorbs the change of endpoints. Since the periodic prefix proportion converges, the full set has limit inferior at least $D_{k,i}$ and limit superior at most $D_{k,i}+1/(9\cdot10^i)$. The original gives strict increase of $K_i$, so $K_i\ge i$. Taking arbitrarily large i for each fixed k gives convergence. For the general forms see [ByPeriods](../TP01/replay/shifts/ByPeriods.lean) and [PrefixError](../TP01/replay/shifts/PrefixError.lean). In [ShiftRate](../TP01/replay/shifts/ShiftRate.lean), `interval`, `natural` and `extremes` establish the finite error, `HasDensity` and equality of the two densities for the very objects in the verification record.

## 3 Reducing the uniform upper bound

For $k>0$ choose $K_j<k\le K_{j+1}$.

| Blocks | Bound on the number of multiples in $[1,n]$ | Reason |
|---|---:|---|
| 1 through j | $n S_j/k$ | Each term contributes at most $n/(x+k)$, then use $x+k\ge k$ |
| $j+1$ | $n/5$ | Original reciprocal sum of this block at most $1/5$ |
| From $j+2$ onwards | $n/(9\cdot10^{j+1})$ | Remainder estimate of the preceding section before changing endpoints |

For $j=0$ the first contribution vanishes and the last is bounded by $n/90$. For $j\ge1$ the first is at most $n/10^{j+1}$, giving a combined first and last contribution at most $n/(9\cdot10^j)\le n/90$. Hence the total is at most $19n/90$. For $k=0$ the remainder argument applies to every block, directly giving $n/9$. See `old`, `cost`, `split_mass`, `cap` and `strong` in [SmallerCap](../TP01/replay/shifts/SmallerCap.lean). An earlier treatment of this solution replaced the original number only at summation and obtained $14/45$. Here we change the information used for earlier blocks by retaining the coefficient decaying with j. Both records are valid. No optimality is claimed.

## 4 A single change reverses zero shift

For any test F on sets and nonnegative integer j,
$$
\exists A\text{ admissible}\ \forall k\ge j\,F(M_k(A))
\quad\Longleftrightarrow\quad
\exists A\text{ admissible}\ \forall k\ge0\,F(M_k(A)).
$$
For the harder direction simply change the sequence to $A'_i=A_i+j$, giving $M_k(A')=M_{k+j}(A)$. The inequality $1/A_i\le(j+1)/(A_i+j)$ preserves divergence. See `retime` in [ShiftWhen](../TP01/replay/shifts/ShiftWhen.lean). This inference permits a change of object.

Now form V by prepending the term 1 to U. For every $k\ge1$,
$$
M_k(V)=M_k(U)\cup(1+k)\mathbb N,\qquad
\overline d(M_k(V))\le19/90+1/2=32/45<3/4.
$$
For zero shift, $M_0(V)=\mathbb N$. Both sequences are admissible and both have upper density less than $3/4$ under every positive shift. Only U still has upper density less than $3/4$ under every nonnegative shift. Both sequences have natural density of the multiples for every shift. For V enlarge the previous period by a factor of $(1+k)$ and use the same remainder argument. This rules out an explanation solely in terms of a divergence between lower and upper limits.

In [ShiftPair](../TP01/replay/shifts/ShiftPair.lean), `claims` proves equivalence of the two existence claims, `one_only` and `positive_and_zero` supply the concrete pair, and `hidden` gives non-extractability from a Lean existential proof value. V is a test object introduced here. No claim is made that the printed proof selected V. See [T32](32-literal.md) for the direct comparison of printed formula and supplementary example.

