---
id: TP01-T28
type: theorem-with-proof
subject: "Testing uniform reuse under the public constraints and any prescribed prefix"
depends_on: [TP01-T15, TP01-T27]
status: "Lean 4.27, including public source constraints, all local observations and a three-layer lower bound"
keywords: [partial observation, proof audit, counterfactuals, admissible continuation, successive stabilisation, technological mediation]
---

# Does supplying a reviewer with several complete blocks suffice?

The two prime sequences in [T27](27-choices.md) may differ very early. Would checking those few primes distinguish them? For a menu containing only the two known alternatives this objection works. Here is a stronger test.

## 1 Review task

Fix any $c>0$ as given in public Problem 12(ii) and use $c'$, a, $R_n$ and the least residue representative rule of [T27](27-choices.md). Choose any sequence $p^0$ meeting the public constraints and any $m\ge0$. Allow every p satisfying the public constraints and $p_i=p_i^0$ for $i<m$. Only that extendible prefix need be supplied. The rest of $p^0$ plays no role in the decision.

A bottom-level judgement can inspect finitely many items at each object. They include $p_i$, $C_i$ and the entire $B_i$ at arbitrary positions and membership of any natural number in $A_p$. Positions may vary by object. Given these exact answers, can the reviewer decide whether **this** $A_p$ can be reused for every positive exponent loss d? Write the question as $\Omega(A_p)$.

> **Theorem T28.** Both truth values of $\Omega$ are realisable in every such class. Given any object in the class and any finite follow-up record as above, there is a compatible object with the opposite truth value. For binary successive stabilisation as in [T15](15-limits.md) the minimum height is exactly 3.

All objects meet the public `ValidMSeq` and `IsGoodSarkozySeq` conditions and the eventual lower bound for the given c. They also satisfy $P^+$. The conditions, prefix and scope of inspection cannot rule out the counterexample. The program results are `scope`, `agreement`, `price`, `twins` and `cost` in [HandoffB](../TP01/replay/specific/HandoffB.lean).

## 2 Why the additional observations do not lower the cost here

Knowing $p_0,\ldots,p_{n-1}$ determines the least residue representatives and complete blocks $B_i$ for $i<n$. If $x<n$ and $x\in B_i$ then $i\le R_i\le x<n$. Thus the prefix determines each such membership question as well. All indices and queried members in any finite review are below some n. Allowing these four kinds of observation therefore supports exactly the same bottom-level judgements as allowing an arbitrary finite prefix of primes. Their practical acquisition costs may be very different.

## 3 Arranging both choices after the same beginning

Keep the given first m entries unchanged. For $i\ge m$ take an arbitrary binary schedule $b(i)$.

* At 1 select the largest prime up to $2^{i+2}$. It strictly exceeds $2^{i+1}$ and cannot duplicate an earlier value.
* At 0 select the least unused odd prime. Since at most i terms have already been used, this choice is at most the ith odd prime and thus by T27 at most $2^{i+2}$.

Each term depends only on the preceding schedule and the current bit. Write $p^b$ for the resulting sequence. For each fixed k the second choice eventually satisfies $(p_i^b)^k\le 2^{i+2}$. The first already exceeds the threshold at $k=2$. Thus by T27
$$
\Omega(A_{p^b})\quad\Longleftrightarrow\quad
\{i:b(i)=1\}\ \text{has density zero}.
$$
See [Supply](../TP01/replay/specific/Supply.lean) and [Blend](../TP01/replay/specific/Blend.lean). Incorporate the follow-up record into a longer prefix, then choose 0 forever and 1 forever for affirmative and negative continuations respectively. This also covers finite adaptive follow-ups. Include all the actual queries in the prefix.

## 4 Why two layers do not suffice

Index the two parameters $i,j$ by one natural number t and let $i(t)$ be the row index. Let a bit $x(t)$ represent an event. Put $S_0=1$ and $S_{t+1}=(t+3)S_t$. When the event occurs set the schedule b to 1 on
$$
[S_t,\ S_t+\lfloor S_t/(i(t)+1)\rfloor)
$$
and to 0 elsewhere. Each finite prefix depends on finitely many events.

If some row i has infinitely many events, along the corresponding subsequence of $2S_t$ the proportion of ones in the prefix has limit inferior at least $1/(2(i+1))$. If each row has only finitely many events, for $S_t\le n<S_{t+1}$ there are at most $2S_{t-1}$ previous ones, a quantity tending to zero after division by n. The new proportion is at most $1/(i(t)+1)$ and row indices with events eventually exceed every fixed bound. Hence the schedule’s ones have density zero if and only if each row has only finitely many events. See `bursts` in [Bursts](../TP01/replay/specific/Bursts.lean).

Use the event construction of [Signals](../TP01/replay/inquiry/Signals.lean). For any three-index question $Q(i,j,k,x)$ pointwise determined by finite prefixes, emit an event in row i each time an initial segment of candidates j is first entirely refuted. At step s search only the first s positions for refutations. See `lost` and `pulse`. The row has finitely many events exactly when $\exists j\,\forall k\,Q(i,j,k,x)$. Combining these steps, any question of the form $\forall i\,\exists j\,\forall k$ reduces to the present $\Omega$ by a prime sequence with each output term locally determined.

In particular substitute `D3` from [Diagonal](../TP01/replay/inquiry/Diagonal.lean). Any two-layer solution would pull back to a two-layer solution there, contradicting the direct diagonal argument. This uses the fact that arbitrary local judgements can be pulled back along such a map. No algorithm identifying the final moment of stabilisation is required.

## 5 Three-layer upper bound and limits

Fix k and N and increase t, checking finitely whether $L_n^k\le R_n$ holds throughout $N\le n<t$. Stabilisation yields the entire tail response. Next increase N for the eventual response. Finally increase k. Since $L_n\ge1$, if the eventual judgement is false for one k, it is false for every larger k. The third layer thus gives the judgement for all positive integer powers, equivalent by T27 to $\Omega$. See `triple_limit`, `simulate` and `obstruction` in [SelectorCost](../TP01/replay/specific/SelectorCost.lean).

**Scope.** If a universal proof puts every term within the specified two-sided range, T19 already gives a negative judgement. If a universal proof of polynomial growth is supplied, T27 gives an affirmative one. Both kinds of material go beyond the observations here. A public file’s proof body can change the class of evidence. In actual reviews with an accessible proof body, inspect that universal constraint directly. The class of all candidate infinite sequences also differs from that of all executable programs. This section cannot establish undecidability for a class of finite program texts.
