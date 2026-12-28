---
id: TP01-T30
type: theorem-with-proof
subject: "How far can the printed and supplementary constructions replace one another at the same c with the same primes and residues?"
depends_on: [TP01-T11, TP01-T19, TP01-T27]
status: "Lean 4.27 checks the general theorem. Section 5 is an independent integer calculation."
keywords: [reusability, parameter choice, individuation of proofs, mathematical understanding, digit construction, witness]
---

# When can one say that a proof supplies a stronger set?

Confine the comparison to one family of questions. For sets A and B, say **A supports more power lower bounds** if A satisfies every eventual power lower bound $L_B(d)$ satisfied by B and some d works only for A. This does not require $B\subseteq A$. We will also prove that $A\setminus B$ is infinite.

The public proof for [Problem 12](../cases/12.md)(ii) first fixes $c\in(0,1)$. Given that c, put $a=\lceil3/\min(c,1/2)\rceil+1$. Following the range actually used in the supplement, choose a prime $p_i$ in each $(2^{i+1},2^{i+2}]$. Implement the congruences with least nonnegative residues. Use the supplementary block scheme of [T27](27-choices.md) to obtain U. The other route follows Tsoukalas et al. [v1, pp. 31–33](https://arxiv.org/pdf/2605.22763v1#page=31) and [v2, pp. 32–34](https://arxiv.org/pdf/2605.22763v2#page=32), using the same sequence $p_i$ and the same residues for the prose construction. Alphabet size m may vary between constructions but is fixed once at the start of each construction.

> **T30.** For each admissible alphabet and admissible choice of spheres below, exactly one of the corresponding prose object and U supports more power lower bounds. There is no tie. Taking $m=2^{2a-1}$ or $2^{4a}$ gives F and G respectively, both admissible. On this family of questions the strict order is
> $$
> G\ \succ\ U\ \succ\ F .
> $$
> All three meet the given c of the original question, the strict divisibility condition $P^+$ and the positivity requirement on integers. None alone serves all positive exponents. Even delivery of the public theorem’s value, the given c, the prime sequence and the residue rule leaves insufficient information to tell whether the prose object strictly outperforms U.

## 1 Specifying the object in the text

Let $b=2m+1$, $m\ge2$, $\theta=\log m/\log b$ and $\lambda(m)=1-\theta$. The original requires $m>b^{1-c/2}$, equivalently $\lambda(m)<c/2$. First take general pairwise coprime $3\le p_i\le4^{i+2}$. Write $L_i=\prod_{j=0}^i p_j$. The residue satisfies $0\le R_i<L_i$, is 0 modulo $p_i$ and 1 modulo all earlier factors. Only the upper bound is explicit in the original. A nonnegative representative is a specific interpretive choice here. The **upper bound** in [T19b](19-choices.md) permits more general signed translations.

Write $V_i=(i+10)^4$ and $D_i=V_i-1$. Choose any integer sequence $K_i$ with
$$
S_i=\big\{v\in\{1,\dots,m\}^{D_i}:\ \sum_j v_j^2=K_i\big\},\qquad
(V_i m^2+1)\,|S_i|\ge m^{D_i}.
$$
Such a choice exists for each i because there are at most $V_i m^2+1$ possible sums of squares. Take
$$
A_i=\left\{L_i\Big(mb^{D_i}+\sum_{j=0}^{D_i-1}v_j b^j\Big)+R_i:\ v\in S_i\right\},\qquad
A=\bigcup_i A_i .
$$
Use the digit set including both endpoints in the original vector formula. Here $K_i$ is the **squared** radius and may vary with i. If K meant the same finite constant across all dimensions there would be no permitted vector once $D_i>K$ and the capacity requirement would fail. We do not adopt that reading.

[Shell](../TP01/replay/sphere/Shell.lean) proves existence by finite pigeonholing. [Numerals](../TP01/replay/sphere/Numerals.lean) verifies injectivity of the numeral encoding and the low-digit bound. [SphereData](../TP01/replay/sphere/SphereData.lean) gives a nonempty instance using the sequence of odd primes. The declarations `canonical` and `synchronized` in [SharedModuli](../TP01/replay/sphere/SharedModuli.lean) further prove that each prime sequence permitted by the supplement and the project’s least nonnegative residues can serve directly as the parameters here. The latter uses the public `sarkozy_CRT_single`. Initially only minimality among natural numbers meeting the congruences was known. Reducing again modulo $L_i$ preserves them, so the number was already below $L_i$.

## 2 From complete blocks to arbitrary N

Set $T_i=L_i b^{D_i}$ and $H_i=(m+1)T_i$. All $x\in A_i$ satisfy $mT_i\le x<H_i$. The blocks are separated. If the smallest term a lies in the same block as both larger terms, then $2a<b'+d'<3a$, the latter inequality using $2(m+1)\le3m$. If a later block contributes, the sum has residue 1 or 2 modulo the factor of a’s block. Thus $P^+$ holds. Again the proof does not need absence of three-term arithmetic progressions on the sphere. See [SpherePieces](../TP01/replay/sphere/SpherePieces.lean) and [SphereLegal](../TP01/replay/sphere/SphereLegal.lean).

Let $N\in[H_i,H_{i+1})$. Block i is complete, so
$$
(V_i m^2+1)a_A(N)\ge m^{D_i},\qquad
N\le b^{u_i},\qquad u_i=1+(i+3)^2+D_{i+1}.
$$
The second bound uses $L_{i+1}\le4^{(i+3)^2}$. We need no assertion that the ratio reaches its minimum on the whole interval before the next block starts. Put $x=i+10$ and $s_i=4x+3$. Then
$$
V_i m^2+1\le b^{s_i},\qquad
s_i+1\le x^3,\qquad u_i\le x^4+6x^3 .
$$
The first inequality uses $x\le 2^x$. Take $\lambda(m)<d\le1$ and $e=1-d$. When $x(\theta-e)\ge7$,
$$
s_i+u_i e\le D_i\theta .
$$
As $e<\theta<1$ this follows directly by bounding the left side by $x^3-1+(x^4+6x^3)e$. Thus $(V_i m^2+1)N^{1-d}\le b^{D_i\theta}=m^{D_i}$. The result holds for larger d as well. A slightly smaller successful parameter gives divergence of the normalised ratio to infinity. See [FourthMargin](../TP01/replay/sphere/FourthMargin.lean) and [SphereEdge](../TP01/replay/sphere/SphereEdge.lean).

Conversely, $a_A(N)=o(N^\theta)$ from [T19b](19-choices.md) applies to all choices of spheres. Hence
$$
\lim_{N\to\infty}\frac{a_A(N)}{N^{1-d}}=
\begin{cases}
0 & d\le \lambda(m),\\
+\infty & d>\lambda(m).
\end{cases}
$$
This settles a whole family of further uses beyond success at the chosen c. For the critical behaviour of U see T19a. Its critical ratio tends to zero along a subsequence. No claim is made here that the entire sequence for U tends to zero at criticality.

## 3 The order is strict and either direction can occur

The d supported by U are exactly $d>\delta=1/(2a)$. If $\theta$ were a nonnegative rational $r/s$ with $s>0$, then $m^s=b^r$. The two sides are respectively 0 and 1 modulo m. Hence $\lambda(m)\ne\delta$. For $m=2^n$ with $n\ge1$,
$$
\frac{1}{n+1}<\lambda(2^n)<\frac{2}{n+2}.
$$
This follows directly from $2^{n+1}<b<2^{n+2}$. Substitute $n=2a-1$ and $4a$ and use $1/a<c/2$ to obtain
$$
0<\lambda(2^{4a})<\delta<\lambda(2^{2a-1})<c/2 .
$$
Both choices of m are thus permitted by the original and give opposite comparisons with U. See [IrrationalCut](../TP01/replay/sphere/IrrationalCut.lean) and [RankLoss](../TP01/replay/sphere/RankLoss.lean).

If A and B have open thresholds x and y respectively with $x<y<1$, then B fails $L_B(y)$. Taking an intermediate d shows that the count of A divided by $N^{1-y}$ tends to infinity. If $A\setminus B$ were finite, A’s count would exceed B’s by at most a constant and B would pass at y, a contradiction. See [CompareGrowth](../TP01/replay/sphere/CompareGrowth.lean). This proves neither finiteness nor infinitude of the reverse difference. No similar ordering is claimed for other uses of these sets.

## 4 Connection to the original proof value

The five declarations in [PairedB](../TP01/replay/sphere/PairedB.lean) have the following roles.

| Name | Judgement |
|---|---|
| `read_answer` | Obtains existence at the given c by a quantifier transformation from the fixed `Erdos12.target_theorem_0` |
| `joint` | Introducing existence with any admissible prose object or the project’s reconstruction from the supplement gives a proof value definitionally equal to the preceding one |
| `separates` | For any qualifying prose object and supplementary object with the two-sided prime bounds, one must support more power lower bounds |
| `bracketed` | The same primes and least nonnegative representatives give two admissible prose objects with opposite comparisons to the supplement |
| `no_rank` | No ordinary function from the existential proof value above to `Prop` can decide accurately for every introduction term whether its witness outperforms the specified U |

The declaration `no_rank` uses proof irrelevance in Lean. It rules out neither inspection of original syntax or m, direct questions about a universal estimate nor transmission of a data-bearing structure. Review should identify whether such additional channels exist and which was used. The unrecorded original search choice cannot be known here. There is no need to assume that the search used either extreme m.

## 5 Two integer exercises for checking

Take $c=1/2$. Then $a=7$. F uses 8192 digits and G uses 268435456. The table requires no enumeration of alphabets or blocks.

| Subsequent query d | F | U | G |
|---|---|---|---|
| $1/2$ | Yes | Yes | Yes |
| $1/14$ | No | No | Yes |
| $16385/229376$ | No | Yes | Yes |

In the last row d exceeds $1/14$ by only $1/229376$. Failure of F is equivalent to $8192^{229376}\le16385^{212991}$. Put $t=16384$. Then $212991=13t-1$ and $8192^{229376}=t^{13t}$. It suffices to prove $(1+1/t)^{13t-1}>t$. Since $(1+1/t)^{t/2}\ge3/2$, $13t-1>12t$ and $9^{12}=282429536481>274877906944=t\,4^{12}$, the required strict inequality follows. See also the [exact integer check](../TP01/verification/sphere_example.py). The exercise shows how a reader can give an operational counterexample distinguishing columns of the table without accepting decimal approximations.

