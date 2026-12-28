---
id: TP01-T21
type: theorem-with-proof
subject: "Which exponent and starting-point records suffice to preserve an eventual positive lower bound?"
depends_on: [TP01-T15, TP01-T17, TP01-T18]
status: "Lean 4.27, including necessity, sufficiency and stratification by class"
keywords: [sampling, identifiability, normalised lower bound, selection of observations, spectrum]
---

# Which exponent samples preserve an eventual positive lower bound?

Write $r_A(n)=a(n)/\sqrt n$. The question $\Phi$ asks whether some $q>0$ gives $r_A(n)\ge q$ eventually. The question $\Psi$ asks whether the real-valued limit inferior is positive. See [T14](14-transfer.md) for the difference. Here we examine a choice open to record makers. For which exponents should judgements at every possible starting point be kept?

## 1 Criterion

Let $S\subseteq\mathbb R$ and give the recipient
$$
T_S(A)=(L_A(c)\ \text{for all real c},\quad Q_A(c,N)\ \text{for }c\in S,\ N\in\mathbb N).
$$
Here $Q_A(c,N)$ states that $n^{1-c}\le a(n)$ for all $n\ge N$, while $L_A(c)$ asserts existence of such a starting point.

Say that S satisfies coverage if there exist $K,r>0$ such that
$$
0<x\le r\ \Longrightarrow\ \exists c\in S,\quad x\le c-\tfrac12\le Kx.
$$
Only relative spacing on approaching the critical exponent from the right matters. For $S=\{1/2+2^{-i}:i\ge0\}$ one may take $K=2$. The sequence $\{1/2+2^{-2^i}:i\ge0\}$ fails, even though both sequences approach $1/2$. See [Spacing](../TP01/replay/sampling/Spacing.lean).

> **Theorem T21.** Let the ambient set U contain a set satisfying P and $\Phi$. On all subsets of U satisfying P, $T_S$ determines $\Phi$ if and only if S satisfies coverage. Under coverage the specified Q alone suffice. Without coverage the minimum height of stabilising limits remains 2 even when each bottom-level judgement may additionally inspect finitely many arbitrary memberships, L at any exponents and Q at any starting points. With finite queries alone and no delivery of the entire $T_S$, the minimum height is 2 at all three query levels.

The assumption on U in the first claim is used for necessity. If U contains no qualifying object satisfying $\Phi$, a constant negative answer suffices without implying coverage. See [HardQ](../TP01/replay/sampling/HardQ.lean), [Achievable](../TP01/replay/sampling/Achievable.lean) and [Sampling12](../TP01/replay/targets/Sampling12.leaninc).

## 2 Why relative spacing matters

For $n\ge1$ the power threshold divided by $\sqrt n$ equals
$$
\exp(-(c-\tfrac12)\log n).
$$
If A has an eventual positive lower bound q, let $a=|\log q|+1$. For sufficiently large n apply coverage at $x=a/\log n$. The resulting c has two properties at once.

- For $m\ge n$ the threshold is at most $e^{-a}\le q$, so $Q_A(c,n)$ holds.
- At n itself the threshold is at least $e^{-Ka}$, a positive constant independent of n.

Thus B sharing these Q responses with A also has an eventual positive lower bound. The argument is symmetric for two objects with identical records. See `transmit` in [Coverage](../TP01/replay/sampling/Coverage.lean). Here c may vary with n. A single fixed exponent gives no such guarantee.

## 3 Why distinctions inside the gaps can be invisible to the whole record

The key estimates for necessity follow. The complete proof is in [sampling](../TP01/replay/sampling).

**Preparation.** Start with $V\subseteq U$, $P(V)$ and $\Phi(V)$, and fix any prefix length m to preserve. Choose $0<a\le1/4$ and $K_0$ sufficiently large so that thereafter $v_N=|V\cap[1,N]|\ge2a\sqrt N$ and $a\sqrt N\ge m+1$. For a nondecreasing quota eventually bounded above by $a\sqrt N$ use the minimum future surplus thinning of T14. Taking $K_0$ large enough ensures that for $N\ge K_0$ the future minimum is attained within $[N,N^3]$. Beyond $N^3$ the surplus is at least $aN^{3/2}$, exceeding the possible surplus at N. The thinned count also touches the quota somewhere in that interval. This controls the possibility that future adjustments to thinning change earlier membership in advance. See [Horizon](../TP01/replay/sampling/Horizon.lean).

**Scheduling intervals.** Let $d_i=1/(i+2)$ and $\beta_i=a d_i$. If coverage fails we can successively choose arbitrarily late integers $x_i$ with pairwise disjoint intervals $[x_i,x_i^{18}]$. For each sampled exponent c and interval i the threshold is either always at least $1/2$ on $[x_i,x_i^{54}]$ or at most $\beta_i/2$ for all $n\ge x_i$. To see this, let $\lambda=\log2/108$ and choose an empty interval $[h,Mh]$ among the right offsets with $M=(|\log(\beta_i/2)|+1)/\lambda$ and h arbitrarily small. Taking $x_i=\lceil e^{\lambda/h}\rceil$ gives $\lambda\le h\log x_i\le2\lambda$. Offsets below h meet the high-threshold condition for $n\le x_i^{54}$. Those above Mh meet the low-threshold condition for $n\ge x_i$. Require also $\beta_i\sqrt n\ge2$ and $n^{-d_i}\le\beta_i/2$ from $x_i$ onwards. See [Gaps](../TP01/replay/sampling/Gaps.lean) and [Schedules](../TP01/replay/sampling/Schedules.lean).

**Encoding signals within intervals.** Use the baseline quota $t(n)=\max(m,\lfloor a\sqrt n\rfloor)$. For each active i, at positions $n\le x_i^{18}$ add another candidate quota
$$
\max(t(x_i^3),\lfloor\beta_i\sqrt n\rfloor).
$$
Take the minimum of all available values. Each is nondecreasing and removal at expiry cannot lower the minimum. The quota is at least m and thus retains the earliest recorded members. Any difference in counts from baseline thinning must occur within an active $[x_i,x_i^{18}]$. Before $x_i^3$ the new option does not lower the quota, and the search horizon of the future minimum is controlled. Inside the corresponding interval the actual ratio is at least $\beta_i/2$ and at a contact point within $[x_i^6,x_i^{18}]$ it is at most $\beta_i$. See [Quotas](../TP01/replay/sampling/Quotas.lean), [Impact](../TP01/replay/sampling/Impact.lean) and [ReadingsQ](../TP01/replay/sampling/ReadingsQ.lean).

**All sampled Q still agree.** For a low requirement all objects meet the threshold within the interval. For a high requirement there is a further contact with the quota after the change, in $[x_i^{18},x_i^{54}]$, with ratio at most $a\le1/4$. Thus for any starting point early enough to see the difference in this interval the universal tail comparison fails for every object. If the start is already past the interval the difference is irrelevant. Comparing starting points individually shows that the whole record is invariant under changes of signal.

**All L also agree.** Contact points force failure of $L_A(1/2)$. If $c>1/2$, take $d_i\le c-1/2$. Throughout sufficiently late intervals the slack reserved for the low threshold ensures success even with an active signal. The same holds outside these intervals. The uniform late bound depends only on c and the schedule fixed in advance, independently of the signals. Hence each additional fixed Q requires inspection of only a finite initial segment. Membership also depends on finitely many signals. See [TracesQ](../TP01/replay/sampling/TracesQ.lean) and [LocalQ](../TP01/replay/sampling/LocalQ.lean).

If only finitely many signals are active, $\Phi$ holds. With infinitely many, $\beta_i\to0$ and the corresponding contact points rule out any eventual positive lower bound. Substituting the candidate elimination signals of T15 simulates any local judgement of the form $\exists i\,\forall j$. One layer does not suffice. The two-layer upper bound pairs a positive rational lower bound and a starting point into one natural number and tests every subsequent position.

## 4 Fixing only L and a prefix of membership facts

Fix U, all of L and m membership responses. Call this range divided if it contains both positive and negative instances of $\Psi$. Now give the recipient the entire $T_S$ as well, retaining the finite queries of the previous section. The declaration `trichotomy` in [ThreeCases](../TP01/replay/sampling/ThreeCases.lean) gives the following.

| Fixed range | Minimum height for $\Psi$ | Explanation |
|---|---:|---|
| Undivided | 0 | Constant on this range. Nonemptiness must be checked separately. |
| Divided and $L(1/2)$ true | 3 | Contains a same-table counterexample of T18. Even all of Q fails to help. |
| Divided and $L(1/2)$ false, S covers | 0 | The ratio cannot tend to positive infinity, so $\Psi$ is equivalent to $\Phi$. |
| Divided and $L(1/2)$ false, S fails to cover | 2 | The preceding construction preserves the whole of L and the specified prefix. |

The two types of division force the truth intervals of L to be $[1/2,\infty)$ and $(1/2,\infty)$ respectively. The former cannot include any smaller exponent since the positive example would then also escape. The latter follows from the positive constant lower bound of the positive example. This stratification does not decide which category any particular dossier occupies.

**Epistemological significance.** For the first task two infinite lists of records can agree in cardinality and limit point while only one supports the promised reuse. For the second, arbitrarily dense sampling may prove ineffective. The value of “adding records” therefore depends on the question being answered.
