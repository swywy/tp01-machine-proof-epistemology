---
id: TP01-T15
type: theorem-with-proof
subject: "How far is proof checkability from decidability of a property of a specified object?"
depends_on: [TP01-T14]
status: "Lean 4.27 checks both abstract lower bounds and an instance built from the public source"
keywords: [epistemology of mathematics, evidence, stabilising limits, descriptive set theory, question semantics]
---

# How far is a sequence of membership queries from receiving a proof?

Problem 12 involves two questions. One can read a proof of a uniform lower bound directly. Alternatively the recipient may be given only a way to inspect individual items and asked to check whether a specified set satisfies that bound. The latter task is made precise below to avoid misattributing its difficulty to the former. See [T14](14-transfer.md) for notation.

## 1 What can be observed?

Fix U. For all objects $A\subseteq U$ satisfying $P(A)$, judge
$$
\Omega(A)\iff\forall c>0\ \exists N\ \forall n\ge N\quad a(n)\ge n^{1-c}.
$$
Here P is given as a promise. The reader need not establish it afresh from individual memberships. Observations have three levels, each including the preceding questions.

| Level | One additional question available | Meaning of height zero |
|---|---|---|
| 0 | Does n belong to A? | For each A some finite membership record fixes the response there |
| 1 | $Q_A(c,N)$, does every term from N onwards meet the bound? | Finitely many exact answers about whole tails are also available |
| 2 | $L_A(c)$, is the bound eventually met for this c? | Finitely many exact answers about eventuality are also available |

The parameter c is any real number. Stronger queries at levels 1 and 2 are counted directly by truth value. It is not assumed that finitely many level-0 queries can settle them. Formally, height zero means
$$
\forall A\,\exists F\ \mathrm{finite}\,\forall B\quad
[(\forall p\in F,\ p(A)=p(B))\Rightarrow G(A)=G(B)] .
$$
F may depend on A and no effective procedure for finding it is required. Height at most $h+1$ means that a sequence of binary judgements $G_m$ of height at most h can be chosen so that for each A there is a point beyond which the judgements agree with G. This point may be unknown. Each inner limit must be taken first. An arbitrary diagonal cannot replace the iterated limits. A stabilising limit can express successive correction of a judgement without guaranteeing that people know when they have reached the correct answer.

**Theorem.** If U itself satisfies P and $\Omega$ or contains such a set, the minimum heights required to judge $\Omega$ at the three observation levels are respectively **3, 2 and 1**. Even restricting the domain to admissible subsets of any U satisfying P and $\Omega$ leaves all three lower bounds intact. Delivering all of L or all of Q as a single observation would give height zero. [Ladder](../TP01/replay/inquiry/Ladder.lean) proves the exact heights, [Complete](../TP01/replay/inquiry/Complete.lean) gives the simulation strength below and the [connection to the actual source](../TP01/replay/targets/Inquiry12.leaninc) checks that the assumptions have a real instance.

## 2 Why upper and lower bounds differ

Take $d_i=1/(i+2)$. Testing just this sequence of exponents tending to zero suffices. For fixed i and N extend the trial endpoint one at a time. The result eventually stabilises to Q. With i fixed, increasing N makes Q stabilise to L. Conjoining the first successively many L values then gives $\Omega$. Skip the corresponding initial steps when the input already includes Q or L. This gives only an upper bound. Counting quantifiers does not guarantee a lower bound.

The benchmark for the lower bound is finite-prefix judgement on $\mathbb N^\mathbb N$. Write $\operatorname{seen}(H)$ to mean that at each input a finite prefix suffices to fix H. For a countable family of such judgements one existential quantifier can be encoded by a union of finite-prefix cylinders. Include the open-set code p itself as an input. Setting $p=x$ gives a diagonal judgement conflicting with any purported decision one level lower. In [Diagonal](../TP01/replay/inquiry/Diagonal.lean), `diagonal_two` and `diagonal_three` respectively exhibit a $\forall\exists$ judgement impossible in one layer and a $\forall\exists\forall$ judgement impossible in two. The diagonalisation uses all finite-prefix evidence. It makes no suggestion that noncomputable properties require arbitrarily many layers.

The main work of the theorem is to transfer these judgements to the actual admissible sets while keeping every permitted observation determined by finite prefixes of the original input.

## 3 Encoding inside one source set

Use a pairing of natural numbers to decode stage t into row i and column j. For each row choose $G_i\subseteq U$ with real-valued limit inferior 2 for its count divided by $n^{1-d_i}$. The thinning lemma of T14 permits this choice. Put $e_{it}=\max\{d_{i+1},d_i-d_t\}<d_i$. Given the previous endpoint r, choose $r<l<s$ in advance such that

- from l onwards the count of U is at least $n^{1-d_{t+1}}+r$ and that of $G_i$ at least $n^{1-d_i}$,
- at l the count of U is at least the count of $G_i$ plus r,
- at s the count of $G_i$ plus l is strictly less than $s^{1-e_{it}}$.

At each positive exponent for U a smaller positive exponent supplies slack. The normalised count of $G_i$ is also below 3 arbitrarily late. A difference of powers absorbs the fixed r and l. These facts ensure the choices exist and let all intervals be fixed before seeing the input signals. At each stage there are only two operations. When the signal is off, retain everything. When on, keep only members of $G_i$ within $(l,s]$.

If a row lights up repeatedly, the corresponding endpoints s repeatedly violate the fixed exponent $d_{i+1}$. If every row lights up only finitely often, for each $c>0$ only finitely many rows have $d_i>c$. Past a sufficiently late stage these rows cause no further interference. The second condition ensures that the slack at l absorbs previous losses, and growth of U carries the count through undisturbed intervals. Thus $\Omega$ holds exactly when every row lights up only finitely often. The output is always infinite and retains P as a subset of U. See [Stages](../TP01/replay/inquiry/Stages.lean), [Windows](../TP01/replay/inquiry/Windows.lean) and [Events](../TP01/replay/inquiry/Events.lean).

## 4 Testing the three levels in turn

**Membership only.** Take any $\forall i\exists j\forall k\,R(i,j,k,x)$ with each R locally determined by some finite prefix. At column s of row i test the candidates $j\le s$. Emit a signal when every candidate in some initial segment first has a refutation with $k\le s$. If some j passes forever there are only finitely many such events. Otherwise fresh initial segments are exhausted repeatedly. Each output membership depends on finitely many stages. A two-layer algorithm would therefore yield a two-layer algorithm for the three-quantifier judgement above, contradicting the diagonal example.

**Q also available.** For $\forall i\exists j\,R(i,j,x)$ keep the signal in row i on while no suitable j has been seen. Each negative response to Q has a finite failure point. Positive responses also need to be shown fixed by finite input segments. If $Q_A(c,N)$ holds then $c>0$ and every row with $d_i>c$ has already seen or will eventually see a suitable j. There are finitely many such rows. Fix these witnesses and all preceding counts, then use the stage lower bounds to protect the rest of the infinite tail. See [Tails](../TP01/replay/inquiry/Tails.lean). Without this step the extra observation could not be included in the lower bound.

**L also available.** Let only row m light up permanently, delaying its start to stage m. Each fixed membership, Q or L agrees with U for sufficiently large m, yet none of the resulting sets satisfies $\Omega$. Thus no finite local record determines the response at U. Further, letting the first failing row determine m simulates any $\forall i\,R(i,x)$.

These arguments give continuous simulations of the respective prefix quantifier classes. They use the prespecified observation spaces. They imply nothing about the running time of Lean kernel checking, the difficulty of automatically finding proofs or the actual number of reviewers.

## 5 Relation to earlier work

- [Genin and Kelly 2017](https://doi.org/10.4204/EPTCS.251.17), §1, Theorems 1.1–1.3, discuss topological characterisations of verifiability, limiting verifiability and solvability of questions. The analysis above concerns a specific question restricted to actual P sets, without relabelling those general results.
- [Ben-Artzi et al. 2015](https://doi.org/10.1016/j.crma.2015.08.002) study computational hierarchies and multilayer algorithms. Compare [Sorg’s preprint v4](https://arxiv.org/abs/2603.18955v4), Definitions 2.7–2.11 and 2.19. Height zero here requires only local finite determination. Stability of the query set itself, sequential discoverability and computability are not added. Thus the lower bounds can constrain stricter finite procedures of the same kind. Upper bounds do not automatically supply algorithms with the required query strategy, error control and halting guarantees.
- [Becher, Heiber and Slaman 2014](https://doi.org/10.4064/fm226-1-4) already use Borel completeness in analysing normal numbers. There is no claim of originality regarding diagonalisation, prefix coding or the general hierarchy method. The particular derivation offered for separate scrutiny embeds these simulations in admissible subsets of any uniform witness and includes every Q for real c in the continuity requirement at the second observation level.

Next keep the same objects but ask whether the real-valued limit inferior is positive. [T16](16-magnitude.md) gives a different answer.
