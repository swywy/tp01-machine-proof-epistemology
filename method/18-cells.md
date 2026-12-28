---
id: TP01-T18
type: theorem-with-proof
subject: "Decision cost for individual records"
depends_on: [TP01-T15, TP01-T16, TP01-T17]
status: "Lean 4.27, for arbitrary fixed tables, ambient sets and known prefixes"
keywords: [local identification, quantifier alternation, finite follow-up checks, counterfactuals, epistemology of mathematics]
---

# How much judgement is still missing in this particular record?

[T16](16-magnitude.md) gives worst-case height. A reviewer may have a narrower question. Given a record already containing boundary conditions and some counts, might that particular record be easier than the worst case? This can be answered record by record.

## 1 Fixing the available information

Fix an ambient set $U\subseteq\mathbb N$, full comparison table T, recorded membership F and length n. The compatible class is
$$
\mathcal C(U,T,F,n)=
\{A\subseteq U:P(A),\ T(A)=T,\ 
\forall k<n\, [k\in A\leftrightarrow k\in F]\}.
$$
The property $P(A)$ includes infinitude and the divisibility condition of [T14](14-transfer.md). Call the class **ambiguous** if it contains both an object satisfying $\Psi$ and one failing it. The condition $\Psi$ means positivity of the **real-valued** limit inferior of the count divided by $\sqrt n$. For a ratio tending to positive infinity this library assigns the real-valued limit inferior the default value 0 and $\Psi$ fails.

No further assumption of uniform growth is made on U. Every local decision may use any finite number of extra membership checks at each object, with locations varying by object. Count layers of pointwise stabilising limits for binary judgements as in [T15](15-limits.md).

> **Theorem T18.** The minimum height for each compatible class is 0 or 3. Ambiguity holds if and only if some $A$ in the class satisfies $E(A)$ and $L_A(c)\leftrightarrow c\ge1/2$ for every real c. The minimum height is then 3 and the possible real-valued limits inferior are precisely $\{0\}\cup[1,\infty)$. Without ambiguity the minimum height is 0.

The empty class also satisfies the formal wording of the last clause. In the absence of compatible objects this licenses no affirmative or negative judgement about an actual object. Knowing that each unambiguous class has a constant solution also does not give a uniform procedure for choosing that constant from table T.

## 2 Proof

**From ambiguity to a starting point for thinning.** By the necessity argument of T17 the negative example A in a pair with opposite answers meets the condition. Conversely, the restoration theorem of T17 yields a positive example with the same table. Set the restoration point $R\ge n$ to retain each recorded membership. Replacing the target constant 1 by any $p\ge1$ yields all such values. The condition $L_A(1/2)$ rules out values in $(0,1)$. See `alternative` and `values` in [Cells](../TP01/replay/magnitude/Cells.lean).

**Concentrating the full difficulty within this record.** Use the A above as the initial object for the block method of [T16](16-magnitude.md). The method needs only $E(A)$. A itself need no longer satisfy $\Omega$. Turn off all trigger bits in the first n stages. Since block t starts at or beyond t, no recorded $k<n$ changes. Each row has only finitely many signals modified, preserving whether any row triggers infinitely often.

The output is an infinite subset of A and still satisfies P. Previously failed power comparisons continue to fail. A previously successful Q must have exponent $c\ge1/2$. Counts are unchanged before the first block and normalised counts are at least 2 thereafter, so all successful Q remain successful as well. The same argument applies to L. Each output membership reads only finitely many signal blocks.

Take any family of predicates $D_{ijk}$ on Baire space locally determined by finite prefixes. Form rows by the candidate elimination procedure in T15. There is a repeatedly triggered row if and only if $\neg\forall i\,\exists j\,\forall k\, D_{ijk}$. Repetition returns the normalised count below some finite bound infinitely often while a positive lower bound persists. Hence the output satisfies $\Psi$ exactly when that formula holds. This is `reduction_at` in [Within](../TP01/replay/magnitude/Within.lean). Inserting the diagonal predicate of T15 excludes height 2. The upper bound of T16 still applies. Without ambiguity take a constant directly, completing the proof.

## 3 Which case actually occurs?

Given U satisfying $P(U)$ and $\Omega(U)$, there is a single $A\subseteq U$ such that
$$
\mathcal C(U,T(A),A,n)
$$
is ambiguous for **every** n. See `nontrivial` in [Dichotomy](../TP01/replay/magnitude/Dichotomy.lean). The declaration `actual_difference12` in the [public integration](../TP01/replay/targets/Magnitude12.leaninc) supplies the source of U. It uses public arithmetic lemmas and the uniform scale substituted in this project.

The quantifiers are easily misread. Every extension of the known prefix still admits another compatible set with the opposite answer. Two distinct sets cannot agree on all finite prefixes. For other A, adding facts can lead into an unambiguous class. The theorem does not pronounce every review useless.

## 4 Limits on explanatory responsibility

If materials identify an exact set definition and readers can exploit its special properties, this further information may admit no reduction to T and a finite prefix. The theorem then cannot be used to deny that readers know $\Psi$. It addresses a specific assurance that supplying the agreed record suffices for recipients to judge any compatible object accordingly. It offers a way to challenge this assurance by giving alternatives within the same record and the cost of further checks. It does not judge whether an individual has actually gained mathematical knowledge.

[T23](23-endpoint.md) later narrows the question to a single real threshold within these same classes of objects. [T24](24-reports.md) compares individual replies with delivery of a summary at once.
