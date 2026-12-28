---
id: TP01-T22
type: theorem-with-proof
subject: "May the larger terms coincide, and may counting endpoints be exchanged?"
depends_on: [TP01-T14, TP01-T15, TP01-T17]
status: "Lean 4.27, public connections TP01.Replay.allowed12 and conventions12"
keywords: [readings of the original problem, strict inequality, same object, technological mediation, counting]
---

# Different consequences of replacing two seemingly similar conventions

In the historical materials for #12 distinguish two choices. May the two larger terms coincide? Should the upper endpoint of the count be strict or inclusive? We test separately what these choices do to a specified use.

## 1 Keeping the two quantifier orders of the original problem separate

For an infinite set of positive integers write
$$
P:\ a<b,\ a<d,\ a\mid b+d\ \Longrightarrow b=d,\qquad
P^+:\ a<b,\ a<d\ \Longrightarrow a\nmid b+d
$$
with all variables in the set. The stronger $P^+$ additionally excludes $a<b,\ a\mid 2b$. In the 1975 material $i<j<k$ for a strictly increasing sequence precludes two equal larger terms in the triple tested, supporting P. Where a restatement omits distinctness, allowing equal larger terms in the test gives a stricter constraint worth examining. This does not identify $P^+$ as the sole intention of the original author. For sources and the 1970 text see the [case review](../cases/12.md).

Let $f_A(X)=|\{a\in A:1\le a<X\}|$. The two possible power conjectures are respectively
$$
\exists c>0\,\forall A\,\exists^\infty X,\quad f_A(X)<X^{1-c},
\qquad
\forall A\,\exists c>0\,\exists^\infty X,\quad f_A(X)<X^{1-c}.
$$
Here A ranges over admissible inputs. On real X the precise sense of $\exists^\infty X$ is **occurrence arbitrarily far out**. Infinitely many reals in a bounded interval do not suffice.

**Both sentences are false under both readings of divisibility.** One set of positive integers satisfies $P^+$ and $\Omega$, hence P as well, and for each $c>0$ eventually satisfies $f_A(X)\ge X^{1-c}$. This is direct evidence. It does not yet show that an earlier set itself meets the stricter condition.

## 2 Which endpoint replacement has a proof?

For any set the following two conditions on **all positive exponents** are equivalent.
$$
\begin{split}
&\forall c>0,\ \forall^\infty n\in\mathbb N,\quad n^{1-c}\le |A\cap[1,n]|,\\
&\forall c>0,\ \forall^\infty X\in\mathbb R,\quad X^{1-c}\le f_A(X).
\end{split}
$$
From bottom to top take large integer X. From top to bottom, given c set $d=\min(c,1)$ and use the stronger lower bound for $d/2$ together with the fact that $\lceil X\rceil-1$ differs from X by at most 1. The slack from the positive power absorbs the loss in changing endpoints. See `equivalent` in [Endpoints](../TP01/replay/readings/Endpoints.lean). This step genuinely uses a different exponent. The equivalence does not directly justify replacement in a pointwise statement at a fixed c or in a tail judgement with fixed starting point.

## 3 A family of constructions with actual members

Let $p_j$ be the largest prime at most $2^{j+2}$, so for $j\ge1$ we have $p_j>4$. For each $i\ge0$ write $k=2i+4$ and $M_i=2^{k^3}$.

1. In $[10M_i,14M_i]$ take a full segment $D_i$ of a residue class, congruent to 0 modulo $p_{2i+1}$ and to 1 modulo all earlier $p_j$. Its modulus is the product of primes through index $2i+1$.
2. In $[20M_i,22M_i]$ take $x_i$ congruent to 0 modulo $p_{2i+2}$ and 1 modulo all earlier primes. Let $\ell_i$ be the product of primes through index $2i+2$. The Chinese remainder theorem and $\ell_i\le M_i$ guarantee the choice.
3. For any binary sequence h take $y_i=x_i+\ell_i$ if $h_i=0$ and $y_i=2x_i$ if $h_i=1$. Combine all $D_i$, $x_i$ and $y_i$ to form $A_h$. The concrete Lean object is `TP01.Reading.Layout.assembly`. The existence of an instance is proved by `TP01.Replay.realize12`.

**Growth.** We have $|D_i|\ge2^{k^3-k^2}$, whose square is at least $44M_i$. For any fixed $0<c\le1$, when $kc\ge32$,
$$
((k+2)^3+4)(1-c)\le k^3-k^2.
$$
Thus between the ends of the current and next dense blocks, the completed $D_i$ suffices for the required power throughout. Larger c are easier. See [Steps](../TP01/replay/readings/Steps.lean) and [Realize](../TP01/replay/readings/Realize.lean).

**Divisibility.** If a larger term belongs to a block later than the smallest term’s, the corresponding prime divides the smallest term. A larger term in its block has residue 0 and one in a later block residue 1 or 2. Thus if any later block contributes, the sum of the two larger terms has residue from 1 to 4 and cannot be divisible by that prime. Within one dense block, the sum divided by the smallest term lies strictly between 2 and 3. Within one isolated pair the two larger terms must both be $y_i$. In this case $x_i\mid2y_i$ holds precisely for $h_i=1$. Hence
$$
P(A_h)\ \text{always holds},\qquad P^+(A_h)\iff\forall i,\ h_i=0 .
$$
Moreover the membership of $2x_i$ reveals $h_i$. Distinct binary sequences give distinct sets. See [Congruences](../TP01/replay/readings/Congruences.lean), [Repeat](../TP01/replay/readings/Repeat.lean) and [ReadingClass](../TP01/replay/readings/ReadingClass.lean).

## 4 Why even all power and tail readings fail to identify strictness

Every object satisfies $\Omega$, $\Phi$ and E, with real-valued limit inferior 0. More strongly, they share the full table T. They even agree on every judgement below for all real starting points s, real c and rounding rules $\rho$ satisfying the displayed constraint.
$$
\rho(X)\le X\le\rho(X)+1\quad(X\ge0),\qquad
\forall X\ge0,\ X\ge s\Rightarrow X^{1-c}\le a_h(\rho(X)).
$$
Here $\rho:\mathbb R\to\mathbb N$ permits rounding down as well as $\lceil X\rceil-1$ truncated at zero, the latter corresponding to a strict upper endpoint. No continuity or monotonicity of $\rho$ is required.

**Proof.** If the two counts differ at $n=\rho(X)$, then $x_i\le n<44M_i$ for some i. Write a for the smaller count. The preceding dense block ensures $a^2\ge n+1\ge X$. The next dense block lies well beyond $4(n+1)$ and until then both counts are at most $a+1$. Failure of the smaller count at X implies $1-c>1/2$, since otherwise $X^{1-c}\le\sqrt X\le a$. Thus
$$
(4X)^{1-c}\ge2X^{1-c}>2a\ge a+1.
$$
Consequently the input with the larger count also fails at $4X$. Any whole tail containing X also contains $4X$, so the universal condition cannot hold for one and fail for the other. Exchange the two inputs to obtain equal responses. See [Plateau](../TP01/replay/readings/Plateau.lean), [Hidden](../TP01/replay/readings/Hidden.lean) and [Rounding](../TP01/replay/readings/Rounding.lean).

**Granularity of the record.** The two objects do have different pointwise counts. The theorem concerns whether the threshold is met throughout a tail. Public raw counts would allow membership of every positive integer to be recovered by successive differences.

## 5 Two different deliverable conclusions

**Can the specified object be reused unchanged?** Take $h\equiv0$ and let $A_0$ be the strictly admissible set above. For any prescribed length n of known prefix, turn on a signal beyond it to obtain a counterexample with the same table, the same real rounded tail record and the same prefix. These materials and finite membership queries alone therefore cannot guarantee a decision of $P^+$ in the class. A single stabilising limit suffices. Given P, test successively for instances of $a<b\le m$ and $a\mid2b$ and reject permanently on finding one. See [OneTest](../TP01/replay/readings/OneTest.lean) and `Layout.class_cost`.

**Can the existential conclusion be transferred to the stricter reading?** The set $A_0$ already handles both quantifier orders of the power conjecture. For any $d>0$ use T14 thinning to choose a proper subset B retaining $P^+$ and positivity of members with $v(B)=d$. B cannot equal $A_0$, whose v is 0. See [Consequences](../TP01/replay/readings/Consequences.lean) and `allowed12` and `conventions12` in [Reading12](../TP01/replay/targets/Reading12.leaninc). Even when different conventions admit a common existential answer, one must still check which set and property are to be reused.
