---
id: TP01-T6
type: theorem-with-proof
status: "Lean checks the merge criterion and binary distinguishability condition. Numerical corollaries are proved separately."
subject: "Can a check valid only for an earlier version require retention of every row?"
depends_on: [TP01-T5]
keywords: [version control, epistemic dependence, explanation, information loss, hypothesis revision]
---

# What changes when the same fact is confirmed before or after merging versions?

## 1 Ambiguity about versions and convergence of evidence

Suppose a link in a problem library may correspond to files from two dates, and the version cited at the time cannot yet be identified. If each file has its own set of possible answer rows, the possible states concerning **what this link supports** should form their union. One must not use a hypothesis from one version and a proof from the other to manufacture an answer supported by neither.

If two pieces of evidence are known to constrain the same proposition jointly, retain rows satisfying both constraints, typically by intersection. If the versions actually ask different questions, first establish common coordinates such as “natural-density reading” and “upper-density reading” and record which are settled and which remain open. Without that mapping the versions should not be merged. This section deals with the first scenario and does not discount the role of conjunction of evidence.

## 2 Common checks only

Write $U$ for possible rows of the version under study and $C$ for rows of other possible versions later considered alongside it. Allow the empty set, corresponding to no merge. With a common factual filter $T$ the permitted rows are $(U∪C)∩T$.

> **Theorem T6a.** If the uniform response of T5 is required for every merge partner and every common coordinate check, retain for each candidate target $s$ both its presence or absence and $\mathcal D_s(U)$. This time retain the latter **even for an absent target**. The record is necessary and sufficient for this task.

**Proof.** A candidate is present in the merge if present on either side. To compute the minimal differences, pool those on both sides and remove strict supersets of other differences. Sufficiency follows from T5. Conversely, first test target presence with no other version alongside. Then merge only $\{s\}$. The target must now be present and its rivals are exactly as before. The reverse tests of T5 recover the entire difference record. See merge_iff in [Context.lean](../TP01/verification/Context.lean).

**Three-item counterexample.** For $U=\{111,110\}$ and $V=\{111,110,100\}$ from the previous section, merge a version admitting only 000 and then confirm the second bit as 0 across both versions. Only 000 remains in the first case, but 100 also remains in the second. A uniform no is permitted in one and deferral required in the other. The result is unchanged if the added version also permits 111. An objection that once left the public response unaffected can matter when another version restores the target’s feasibility.

This can also be realised with failure policies. Without failures both allow only 111. With a alone failed both give $\{111,000\}$, with b alone failed they give $U,V$ respectively, and with total failure both admit everything. Taken separately, all four scenarios give the same uniform responses under every common coordinate update. Asking only about at most one failure and then specifying a second bit of 0 distinguishes them. [public.py](../TP01/verification/public.py) checks the four individual scenarios and the final joint query.

## 3 Checking one version separately

A new fact may hold only for one earlier version, for example a check record referring to a specific commit. First update that version with the local fact $T_0$, then merge it with other possible versions and finally apply $T$ common to all versions. This gives

$$
\big((U∩T_0)∪C\big)∩T .
$$

Moving the local filter outside the union freely requires $C$ to satisfy the same restriction. Both kinds of filter fix some coordinates only. Any number of common facts may be used. The coordinate sets on which local facts may act form a nonempty family $K$, typically including the empty coordinate set. Let $\mathcal S$ comprise target rows eligible for public reporting. The two uniform answers are the special case $\mathcal S=\{0^r,1^r\}$.

For each $v,s$ let $I(v,s)=\{i:v_i=s_i\}$. Fix the values of $v$ on $H∈K$ and fix its common values with $s$ on $I(v,s)$. Let $B(v,s,H)$ be all rows satisfying both requirements.

> **Theorem T6b.** Without further restrictions on possible row sets, preserving public responses in every such context is equivalent to preserving the complete row set if and only if
> $$
> \forall v,\quad\exists s∈\mathcal S,\ H∈K:\quad B(v,s,H)⊆\{s,v\}.
> $$

**Sufficiency.** If $v=s$, test presence of $v$ directly by fixing all coordinates without adding another version. For $v≠s$, first fix $v|_H$ locally for the version under study, add an alternative version admitting only $s$, then confirm $I(v,s)$ across versions. If $v$ is in the original dossier it still competes with $s$ and $s$ cannot be reported. If absent, only $s$ remains. The same suite of tests reveals the presence of any row.

**Necessity.** Suppose a row $v$ fails the condition. Compare the full set of rows with the set obtained by deleting only $v$. The row $v$ cannot be a candidate target, since choosing itself would satisfy the condition. If deletion changes a response, $v$ must have been the sole rival blocking some target $s$. All common checks lie within $I(v,s)$ and the local checks must agree with $v$ as well. Since the condition fails, a third row $w$ passes both stronger specifications. It still blocks $s$ after deletion, a contradiction. See exposure_iff, self_probe and competitor_probe in Context.lean.

**Binary case.** With only two values per bit, the box contains at most $s,v$ exactly when they differ in at most one place or all disagreements lie within $H$. Given at least two disagreements and a free one among them, change that bit of $v$ to the value in $s$ to obtain a third row. The converse follows bit by bit. See pin_bool and binary_criterion.

## 4 A specific threshold

Let local checks cover at most $c$ coordinates and suppose every set that small is available. Write $\rho$ for the maximum Hamming distance of a row to its nearest candidate target, that is, $\rho=\max_v\min_{s∈\mathcal S}|\Delta_s(v)|$. If $\rho≤1$ the minimum is $c=0$. Otherwise the minimum is $c=\rho$. With **two uniform answers**, a row with $j$ ones lies at distance $\min(j,r-j)$ from its nearest endpoint, so $\rho=\lfloor r/2\rfloor$. Thus

$$
c_{\min}=
\begin{cases}
0,&1≤r≤3,\\
\lfloor r/2\rfloor,&r≥4.
\end{cases}
$$

This gives the first level of local review at which every lossless public record already suffices to recover the full row set. It prescribes no amount of local evidence an institution ought to collect and does not suggest that entering such evidence proves a conclusion.

**Four readings.** Compare all 16 rows with the 15 obtained by deleting 1100 alone. With at most one local fact, 1100 lies at distance 2 from either endpoint, so deletion cannot alter a public response. Now fix the first two bits as 1 in the earlier version only. Add a possible version admitting only 0000 and fix the last two bits as 0 across versions. The complete dossier retains $\{1100,0000\}$ and the reduced one only $\{0000\}$. The former yields deferral and the latter a uniform no. This difference requires no inspection of how a model generated the proof.

## 5 Independent enumeration and applicability

[context.py](../TP01/verification/context.py) first performs 138,240 direct interaction checks for two readings, covering all original row sets, local facts, merge partners, common facts and targets. It compresses larger problems using the equivalence between empty merges and presence queries, and between singleton merges and rival queries. For the first three reading counts it also traverses every nonempty candidate target set. See [context-results.json](../TP01/verification/context-results.json).

| Readings | All possible original row sets | Common checks and merging only | Up to 1 local check | Up to 2 local checks |
|---:|---:|---:|---:|---:|
| 1 | 4 | 4 | 4 | 4 |
| 2 | 16 | 16 | 16 | 16 |
| 3 | 256 | 256 | 256 | 256 |
| 4 | 65,536 | 14,420 | 55,812 | 65,536 |

If two versions must share a background or only specific branches are permitted, arbitrary singleton merges may be inadmissible. Mathematical links between items may also prevent deletion of a specified row by the allowed rules. The next section, [T7](07-joint.md), explicitly restricts rules, sources and candidate responses while **still** allowing no merge and merger with a singleton target. When these operations are excluded, necessity cannot simply be carried over.
