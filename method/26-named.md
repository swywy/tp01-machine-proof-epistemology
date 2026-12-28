---
id: TP01-T26
type: theorem-with-proof
subject: "Exact endpoint and robustness of the named set in Problem 12(i)"
depends_on: [TP01-T14, TP01-T17, TP01-T22, TP01-T23]
status: "Lean 4.27, additional proof after importing the original file in full"
keywords: [public witness, mathematical reuse, real-valued limit inferior, endpoint, counting error, proof dependence]
---

# Computing the limit inferior and settling the endpoint for the original example

The final proof of Problem 12(i) in the [APN file record](../cases/12.md) directly gives the name `Erdos12.MyGoodSet`. This fixes an object for the question “What else holds of the same set?” The original declaration requires a positive real-valued limit inferior. Lines 1214–1224 prove this with an eventual lower bound $1/3$ and an upper bound 2 at arbitrarily late positions. The derivations below extend the very same definition. They use specific lemmas of the public proof. No claim is made that the original authors announced these values, nor is priority claimed for their discovery.

## 1 Results

Write $A$ for the set above, $a(N)=|A\cap[1,N]|$ and $r(N)=a(N)/\sqrt N$. The set contains only positive integers and satisfies the stronger $P^+$ of [T22](22-readings.md). For any $a,b,d\in A$ with $b,d>a$, even when $b=d$, we never have $a\mid b+d$. Also

$$
\liminf r(N)=\tfrac12,\qquad
a(N)-\tfrac12\sqrt N\longrightarrow+\infty .
$$

Hence the real p for which $r(N)\ge p$ holds eventually are exactly $p\le1/2$. The c for which $a(N)\ge N^{1-c}$ holds eventually are exactly $c>1/2$. One endpoint is included and one excluded. The constants and exponents play different roles in the two judgements.

Both judgements and the real-valued limit inferior persist after arbitrary finite additions and deletions. Such changes may destroy $P^+$, so robustness does not extend to every property. See `stronger` in [RepeatedA](../TP01/replay/specific/RepeatedA.lean), `margin_grows` in [MarginA](../TP01/replay/specific/MarginA.lean) and `robust` and `full` in [ExactA](../TP01/replay/specific/ExactA.lean).

## 2 Does the original example withstand the stronger reading?

In lines 94–127 of the original file, $q_0=5$, $q_{i+1}>q_i$ are constrained primes, $K_0=729$, $K_{i+1}=P_i=K_iq_i$ and $M_i=P_i^8$. Block i lies in $[M_i,2M_i]$ and also satisfies
$$
n<M_i+D_i P_i,\quad D_i=\lfloor P_{i+1}^4/2\rfloor,\qquad
n\equiv1\pmod {K_i},\quad n\equiv0\pmod {q_i}.
$$

The original declaration `my_good_set_is_good` has ruled out distinct summands. Check $a<b$ with $a\mid 2b$. If a and b lie in successive blocks in the sense of earlier i and later j, $q_i$ divides a but cannot divide $2b$ since $b\equiv1\bmod q_i$ and $q_i\ge5$. Within one block, the k of $2b=ka$ can only be 3 or 4. But a and b are both 1 modulo 3, forcing k to be 2 modulo 3. This is impossible. The argument reuses modular and location lemmas in the source. The strengthening fails for arbitrary sets satisfying P, as the counterexample in T22 shows.

## 3 Exact increments and the remainder

Since $K_i$ divides $M_i$ the starting point itself is absent. The source’s `f_val_in_good_set` and `f_val_inj` give a distinct member for each $0\le j<D_i$ of the form
$$
M_i+x_i+jP_i,\qquad 0<x_i<P_i.
$$
Conversely index members in $(M_i,M_{i+1})$ by $\lfloor(n-M_i)/P_i\rfloor$. Each index is below $D_i$ and the assignment is injective by `g_val_inj` in the source. This gives an exact equation and a partial-count lower bound
$$
a(M_{i+1})=a(M_i)+D_i,\qquad
a(N)\ge a(M_i)+t
\quad(0\le t\le D_i,\ M_i+tP_i\le N).
$$
See `step` and `step_lower` in [CountA](../TP01/replay/specific/CountA.lean).

Each block has at least one member, giving $a(M_i)\ge i$. Fix any natural k. For $i\ge k+3$ separate the last block to get
$$
2a(M_i)\ge P_i^4+2k+2.
$$
Earlier blocks supply enough members to absorb the rounding loss. Take $M_i\le N<M_{i+1}$ and let $t=\lfloor(N-M_i)/P_i\rfloor$. If $t\le D_i$, use
$$
N<M_i+(t+1)P_i\le(P_i^4+t+1)^2
$$
together with the partial-count lower bound to obtain $\sqrt N+2k\le 2a(N)$. If $t>D_i$, the block is exhausted and $a(N)\ge a(M_{i+1})$, so apply the estimate to $i+1$. The formal proof gives a uniform starting condition $N\ge M_{k+7}$. This is stronger than a lower bound on the limit inferior alone.

## 4 Why exactly 1/2?

Applying `count_upper_bound` in the original file gives at $M_{i+1}$
$$
r(M_{i+1})\le\tfrac12+\frac{2P_i^4}{P_{i+1}^4}
=\tfrac12+\frac{2}{q_{i+1}^4}.
$$
The prime sequence is strictly increasing, so the right-hand side tends to $1/2$. Even if B is contained in A only at all sufficiently large positions, early extra members introduce just a constant error. There is still no eventual lower bound strictly above $1/2$. For eventual containment in the other direction, the arbitrarily large remainder in the preceding section keeps $1/2$ itself an eventual lower bound. Having both directions gives `robust`. This also shows that changing the count from $n\le N$ to $n<N$ loses at most one and cannot change this endpoint. The last sentence is a paper corollary of the estimates above. The program also includes the general analysis of counting conventions in [T22](22-readings.md).

## 5 Consequences for the argument

[T23](23-endpoint.md) describes the gap left by omitting a question at $p>1$ in specific ambiguous record classes. The value here is $1/2$, in the range that [T17](17-recovery.md) proved recoverable from the whole table. General nonrecoverability cannot properly be invoked to doubt it. Inspecting the original example, obtaining finer counting lemmas or having a sufficiently complete table can all change what one is entitled to report. Evidence requirements vary with the object and the predicate queried. This positive case matters as much as the negative examples of nonrecoverability.
