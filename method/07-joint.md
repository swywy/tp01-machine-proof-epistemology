---
id: TP01-T7
type: theorem-with-proof
status: "Lean 4.27.0 checks the general necessary and sufficient condition. Numerical special cases are derived separately by analysis."
subject: "How version-specific evidence, source distinguishability and disjunctive rules jointly determine the capacity to answer publicly"
depends_on: [TP01-T4, TP01-T6]
keywords: [epistemic dependence, norms, review, versions, formalisation, sufficiency, necessity]
---

# A general criterion and the cost of anonymous review

## 1 Restricting three aspects together

This section brings together the **source policies and permitted conclusions** of T4 and the **version merges, local evidence and public responses** of T6. It addresses the following question.

A single question has several explicit readings. One version of the original dossier admits several answer vectors. Under prescribed arrangements some source failure scenarios can be examined. New facts valid only for this version can also be added locally before merging with other possible versions and imposing common facts. The public interface reports only whether any of a specified range of candidate rows is uniquely supported and defers in every other case. When is a record adequate for all these public queries **already obliged** to preserve the complete feasible row set for each available policy?

The issue is informational equivalence of two tasks. The ethical judgement of whether a full dossier ought to be kept is distinct from the computational question of which records support which responses. For users, equivalence means that anyone intending to promise readers the first service may not discard distinctions needed for the second.

**Notation.** The readings $R$ and dependency domains $D$ form finite sets. Code agreement with each baseline answer as 1 and write a row as $v⊆R$. The baseline $R$ is the only row in the absence of failures. With a mixture of yes and no in the baseline, the two vectors for uniform yes and uniform no are complementary mixed rows. The general criterion does not require all-ones or all-zero candidates.

- The row families $M_F$ increase monotonically with $F$ and satisfy the rule restriction in [T4](04-alternatives.md) for the family $\mathcal L$ of permitted alternatives. This family contains all singletons and has no empty member.
- Available review policies $P∈\mathcal C$ are downward closed, with $U_M(P)=⋃_{F∈P}M_F$. Only the unions for available policies are promised recoverable. Individual exact $M_F$ that cannot be queried separately may be unrecoverable.
- Let $\mathcal S$ be the candidate rows. The family $K$ of coordinate sets available for local verification is nonempty and values are unrestricted. Verify locally on $U_M(P)$, then merge with any other set of possible rows and filter by arbitrary common coordinate facts. An affirmative public response for a candidate requires that the surviving set consist of just that candidate. See [T6](06-versions.md).
- Let $B(v,u,L)$ comprise all rows agreeing with $v$ on $L$ and with both $v,u$ on every coordinate they have in common. The row $u$ may hold in another possible version. This branch need not support it.

## 2 Criterion

> **Theorem T7.** All the restricted public queries suffice to recover the full row set under each policy if and only if the following test always succeeds.
>
> Choose an available $P$, a nonempty $H∈\max P$ and a nonbaseline row $v$ outside $\mathcal S$. Label each maximal scenario $J∈\max P$ with a permitted $L_J∈\mathcal L$ satisfying $L_J∩v=∅$. There must exist an available $Q$, a candidate $u∈\mathcal S$ and a local coordinate set $L∈K$ such that $H∈Q⊆P$ and
>
> $$
> \forall F∈Q,\ \forall w∈B(v,u,L)∖\{u\},\qquad
> v⊆w \quad\text{and}\quad
> \exists J∈\max P:\ F⊆J,\ w∩L_J=∅ .
> $$
>
> This test uses only the institutional arrangements, coordinates and permitted rules. No prior enumeration of all possible pairs of dossiers is necessary. The test itself may still be expensive for very large problems.

Intuitively $v$ is a row admitted by one dossier and excluded by another. Each $L_J$ gives a reason for excluding it. We must be able to put it in competition with a candidate $u$ while ensuring that the reasons in the other dossier also exclude the remaining rivals. If $w$ fails to retain every positive item of $v$, the rule that excluded $v$ need no longer apply to $w$. If there is an $F$ for which $w$ satisfies all the relevant labels, exclusion is likewise no longer guaranteed.

## 3 Proof

**Sufficiency.** If the dossiers differ, take $v∈U_M(P)∖U_N(P)$ and a maximal element $H$ with $v∈M_H$. If $v$ is itself a candidate, assign the values of $v$ on any permitted set of local coordinates, merge no other version and fix all coordinates to $v$ in common. This already distinguishes the dossiers. If $v=R$ then N admits it at $H$ as well, a contradiction. Thus assume $v$ belongs to neither category and $H$ is nonempty.

Each $N_J$ excludes $v$. By the rule restriction of T4, choose a label $L_J$ disjoint from $v$ such that each row of $N_J$ containing $v$ hits $L_J$. Take $Q,u,L$ provided by the criterion. Assign the values of $v$ locally on $L$ for the version in question, merge a version admitting only $u$ and finally fix the common values of $v,u$. In M, $v$ survives and blocks uniqueness of $u$. If any other row $w$ survives in N, it must come from some $F∈Q$. By monotonicity it also belongs to $N_J$, yet contains $v$ and misses $L_J$, a contradiction. The public responses differ.

**Necessity.** Suppose some choice $P,H,v,(L_J)$ fails the test. Construct a strict dossier N. With no failures allow only the baseline. For nonempty $F$ admit every $w$ satisfying the following rules.

$$
v⊆w\ \Longrightarrow\ w∩L_J≠∅\quad
\text{for each }J∈\max P\text{ with } F⊆J .
$$

Outside $P$ no restrictions apply. A more permissive dossier M additionally admits $v$ only at $H$. Both are monotone since strict supersets of $H$ lie outside $P$. They also meet the rule restriction. At $H$ only the conclusion $L_H$ was originally in effect. Strengthen its premise $v$ separately to $v∪\{i\}$ for each $i∉v$, giving one rule per item. This adds only $v$. All other exact scenarios are unchanged. See strict_ok and loose_ok.

N excludes $v$ under $P$ whereas M admits it. If public responses distinguish them, $v$ must block a unique candidate $u$ warranted only in N, and $H$ must lie in the policy $Q$ queried. If $Q$ contained a scenario outside $P$, N would already admit $v$, hence $Q⊆P$. The local check must agree with $v$ and the common check must be restricted to coordinates shared by $v,u$. Let $L$ be the local coordinate set. Every $w∈B(v,u,L)∖\{u\}$ would pass both checks. Hence N must exclude it at every nonempty $F$ in $Q$. By construction of N it must contain $v$ and violate at least one effective rule. For $F=∅$ reuse the rule at the nonempty $H$. This gives precisely the witness to the criterion assumed absent, a contradiction.

In [VersionPolicy.lean](../TP01/verification/VersionPolicy.lean), version_policy_iff checks both directions and extract proves how a difference supplies a test witness. The theory confers no status as independent reliable evidence on a merge partner. A possible singleton version in the proof tests whether the record handles all admissible contexts. It does not represent the discovery of a second historical document.

## 4 Computable special cases

Assume additionally that the baseline itself is a uniform answer and that the public candidates are all ones and all zeros. Allow all nonempty disjunctions of at most $w≥1$ items and local checks of at most $c$ items of either value, with unrestricted common checks. Assume $d=|D|≥1$ and $r=|R|≥1$.

| Policy | Least $c$ forcing preservation of full row sets for $r≥4$ |
|---|---:|
| All individual named policies $↓F$ | $\min(\lfloor r/2\rfloor,w)$ |
| Only up to $k$ failures with $1≤k≤d$ | $\min(\lfloor r/2\rfloor,w\binom dk)$ |
| All anonymous count levels | $\min(\lfloor r/2\rfloor,w\binom d{\lfloor d/2\rfloor})$ |

For $r≤3$ the minimum $c$ is always 0. With only a no-failure policy or no sources, the baseline is already fixed and the minimum is also 0. Here $c$ counts **all coordinates valid for only one version**. In T4, $b$ counts **additional contrary premises in itemwise diagnosis**. Both task and count differ.

**Upper bound.** [T6b](06-versions.md) gives the half-coordinate upper bound and the zero bound for $r≤3$. Suppose a policy has $m$ maximal elements. Check locally every coordinate in each $L_J$, at most $wm$ in total, fixing them all to 0. Take all ones as candidate. The coordinates shared between $v$ and all ones are precisely the positive items of $v$. Hence every rival contains $v$ and violates the label at some maximal element above its scenario. Take $Q=P$. Each individual named policy has just one maximal element.

**Lower bound.** For a level in the table take $m$ maximal elements and put $h=\min(\lfloor r/2\rfloor,wm)$. When $h≥2$ take a row $v$ with exactly $h$ zero bits. Partition the zeros into at most $m$ nonempty groups of size at most $w$, using them as labels of maximal scenarios and repeating if there are fewer than $m$ groups. Construct the two dossiers of §3.

All maximal scenarios have the same number of sources. In an anonymous menu, if $Q$ contains the selected $H$ and $Q⊆P$, only $Q=P$ is possible. In a named menu set $P=↓H$ directly. Any available policy containing $H$ and lying within $P$ must again equal it. Suppose fewer than $h$ local items are available.

- For the all-no candidate, $v$ has at least $h$ positive items. Change one unchecked positive to 0. The resulting row fails to contain $v$ and still differs from all no. It violates the first condition of T7.
- For the all-yes candidate, choose an unchecked zero and change it to 1, leaving a row still different from all yes. This zero belongs to the label of at least one maximal element $J$. Take $F=J$. The only maximal element above it is itself, and the new row hits its label. Thus the second condition of T7 fails.

If $h=1$ we have $r≥4,w=m=1$. Take a row with two zeros and at least two positives, label one zero and allow zero local bits. Changing one positive and the labelled zero respectively gives the same objections. These numerical formulae are combinatorial corollaries derived by hand. The Lean file checks the general criterion.

## 5 Cross-checks

[version_policy.py](../TP01/verification/version_policy.py) uses two sources, three readings, 5 dictionaries of alternative conclusions, 8 candidate sets, 9 local coordinate restrictions and all 31 nonempty policy menus. One part groups directly by public responses. The other enumerates the rows, labels and available queries of T7. All **11,160** judgements agree. A full grouping of dossiers without acceleration is included for a partial check. See [results](../TP01/verification/version-policy-results.json). Some candidate sets contain one row or more than two to detect errors hidden by the symmetric binary case.

With four readings [context.py](../TP01/verification/context.py) also directly enumerates actual row families allowed by the specified rules. With singleton conclusions and one maximal scenario there are 2,480 families. Zero local items distinguish only 892 classes. One item separates them all. For two maximal scenarios that cannot be queried separately, take pairwise unions of these 2,480 families. The 6,150,400 ordered pairs yield 15,902 distinct merged row sets. With 0, 1 and 2 local items the counts distinguished are 3,590, 14,062 and 15,902 respectively. Under identical rules, the inability to query sources separately costs an additional local fact to give a uniform response the same diagnostic power.

**Outstanding objection.** The numerical conclusions use the entire permitted range of responses, including artificial possible versions and worst-case rule dictionaries. For a few historical versions already archived, compare admissible actions on those dossiers directly. The requirements will often be smaller. If definitions lack reliable correspondence across versions, the coordinates themselves have yet to be properly specified. The criterion cannot automatically supply a semantic guarantee.
