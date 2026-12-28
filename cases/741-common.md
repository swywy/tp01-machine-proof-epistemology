---
id: TP01-C741-W
type: theorem-with-proof
status: "Analytical proof and Lean check in this study. The original construction and central strategy of refutation are due to Ilia Pauzner. No external peer review."
subject: "Can the same counterexample answer two versions that agree in their answer?"
depends_on: [TP01-C741-L, TP01-C741-S]
keywords: [semantic transfer, common counterexample, density, partition, Hamming distance, technological mediation]
---

# One counterexample can refute both the natural- and the lower-density versions

## 1 Logical form of the problem

For $E⊆ℕ$ write $c_E(n)=|E∩[0,n)|$. Let $\ell(E)$ and $u(E)$ be the lower and upper limits of $c_E(n)/n$. Write $N(E)$ for existence and positivity of the limit and $L(E)$ for $\ell(E)>0$. Given a property $P$, write $Z_P(A)$ to mean that A satisfies the parent condition $P(A+A)$ and that no bipartition makes both colour self-sumsets satisfy P.

Two existing counterexamples support $∃A\,Z_N(A)$ and $∃A\,Z_L(A)$ respectively. The [natural-density counterexample](741-spectrum.md) can be partitioned into two parts whose self-sumsets both have lower density $1/4$. In the [lower-density counterexample](741-lower.md) the parent self-sumset lacks a natural density. Neither directly proves $∃A\,(Z_N(A)∧Z_L(A))$. Passing from “for each reading there is a counterexample” to “there is a counterexample usable for both readings” requires further argument.

> **Common counterexample theorem W.** There exists $A⊆ℕ$ such that
> $$
> \lim_{n\to\infty}\frac{c_{A+A}(n)}{n}=1,
> \qquad
> \forall A=A_1⊔A_2,\quad
> \min\{\ell(A_1+A_1),\,\ell(A_2+A_2)\}=0 .
> $$
> Thus one A witnesses both $Z_N(A)$ and $Z_L(A)$. More generally, this same A refutes the corresponding bipartition statement for every set property P satisfying $N(E)⇒P(E)⇒L(E)$.

The last assertion uses only the directions of implication. The parent self-sumset satisfies N and hence P. At least one colour self-sumset fails L and thus fails P. For instance one may require positive lower density with the difference between upper and lower density bounded by a given nonnegative constant. The result does not extend to the positive upper-density version. Positive upper density does not in general imply positive lower density.

**Source of the method.** The stages, special numbers, enumeration of configurations, digit labels and endpoint count for refuting the lower-density version come from [Ilia Pauzner’s proof, lines 185–374](https://github.com/ilpauzner/formal-conjectures/blob/aa88a549a5c17fce7cc97aef62949ebab69e2fb9/FormalConjectures/ErdosProblems/741.lean#L185-L374) and [794–967](https://github.com/ilpauzner/formal-conjectures/blob/aa88a549a5c17fce7cc97aef62949ebab69e2fb9/FormalConjectures/ErdosProblems/741.lean#L794-L967). Here I change the allowed positions within each period, introduce a sparse set of translations based on Hamming distance and reprove the estimates for every prefix of the parent self-sumset. This is a derivation for the common-witness question. Public proofs of both negative answers already exist. No priority is claimed for solving those problems.

## 2 The key finite lemma

Given a positive integer k, put $b=32k$ and $m=2^b$, and represent the standard representatives in $\mathbb Z/m\mathbb Z$ by binary strings of length b. Let
$$
U=\left\{\sum_{i∈I}\epsilon_i 2^i\bmod m:
 I⊆\{0,\ldots,b-1\},\ |I|≤k,\ \epsilon_i∈\{-1,1\}\right\}.
$$
The set U contains zero. The following two estimates hold simultaneously.
$$
|U|≤2^{12k},\qquad
 |J+U|≥(1-16/k)m\quad (J⊆\mathbb Z/m\mathbb Z,\ |J|≥m/2).
\tag{1}
$$

The first follows by counting,
$$
|U|≤\sum_{i=0}^k\binom bi2^i
≤16^k\sum_{i=0}^b\binom bi(2/16)^i
=16^k(9/8)^{32k}≤2^{12k},
$$
since $(9/8)^4<2$. Thus even when adding U to itself the fraction of positions reached is at most $|U|^2/m≤2^{-8k}$.

For the second, let $f(x)$ be the minimum Hamming distance from x to J, with x uniform on all binary strings. Changing one bit changes f by at most 1. Every real-valued function with this property satisfies $\mathrm{Var}(f)≤b/4$. Induct on b. Fixing the last bit gives two functions. The overall variance is the average of their variances plus one quarter of the squared difference of their means. With other bits fixed the values differ by at most 1, so their means also differ by at most 1. At length zero the function is constant, completing the induction.

At least half the points have $f=0$. By Cauchy–Schwarz, $(\mathbb E f)^2≤\frac12\mathbb E(f^2)$, so $\mathbb E(f^2)≤2\,\mathrm{Var}(f)≤b/2$. The fraction of points at distance greater than k from J is at most $b/(2k^2)=16/k$. For distance at most k, subtracting the place values of the two strings as ordinary integers gives a sum of at most k signed, distinct powers of two. The point therefore belongs to $J+U$. This proves the assertion for ordinary addition modulo m without treating bitwise exclusive or as group addition. A negative lower bound for finitely many initial k does not affect the eventual estimate.

## 3 Construction

All intervals contain integer points, including the left endpoint and excluding the right. Begin with $[0,16)$ and set $M_1=16$. Stage k starts at $M=M_k$ for k beginning at 1. Use b, m and U for this stage. Apart from M, the following quantities are recalculated at each stage.
$$
q=m/2,\quad d=2m^2,\quad B=8m^3,\quad Q=B^{d+1},
\quad L=4MQ,\quad D=4mL,\quad P=mD,\quad N_0=10mP=40m^3L .
\tag{2}
$$

First take $I=[M,L)$ and $J_0=\{aL:1≤a<40m^3\}$, together with the following special numbers.
$$
h_{j,v}=(j+1)D+B^{\tau(j,v)},\quad
0≤j<m,\quad 0≤v<2m,\quad \tau(j,v)=1+2mj+v .
\tag{3}
$$
The indices range from 1 to d. All special numbers exceed L, are below $2P<N_0$ and lie outside $J_0$. Those in the last group exceed P. We will account separately for the carry across periods.

A configuration chooses q distinct groups among the m groups. In each chosen group it selects m distinct special numbers and labels them bijectively with $0,\ldots,m-1$. Unselected coefficients are 0. Selected coefficients equal their labels. In index order $\tau$ write the coefficients as $a_1,\ldots,a_d$. The configurations form a nonempty finite list, for example in lexicographic order of group, within-group index and label. Write R for its length. Assign to configuration r the interval $[N_r,N_{r+1})$ for $0≤r<R$, where
$$
N_{r+1}=4mN_r,\qquad M_{k+1}=N_R .
$$
For a single configuration write $S=N_r,\ T=N_{r+1}$ below. All endpoints are multiples of P. The construction proceeds by finite steps. No claim is made about the practical cost of enumeration.

Write $x_t=\lfloor x/B^t\rfloor\bmod B$. The current configuration defines
$$
\phi(x)=x_0+\sum_{t=1}^d a_t x_t\pmod m.
$$
Add to A all w in $[S,T)$ satisfying the next three conditions. Call this set W for the configuration.
$$
\begin{aligned}
w\bmod P&=uD+x,\quad u∈U,\quad 0≤x<D-Q,\\
w_t&≤B-2\qquad(1≤t≤d),\\
\phi(w)&=0.
\end{aligned}
\tag{4}
$$
Read u in U using representatives $0,\ldots,m-1$. The only elements of A are the initial segment and the $I,J_0,h,W$ listed at each stage. Earlier stages contribute only elements below M. All configurations in one stage share U, D and P. Only the digit coefficients and the resulting W vary. This fact is crucial to §5.

## 4 The parent self-sumset has natural density 1

Divide each period of length P into m subintervals of length D numbered $0,\ldots,m-1$. In any full period of a configuration fix $u∈U$. Subinterval u contains exactly
$$
F=\frac{D-Q}{m}\,\eta,\qquad
\eta=(1-1/B)^d≥1-\frac{1}{4m}
\tag{5}
$$
elements of W. Indeed, $Q\mid D,P$. The permitted consecutive length $D-Q$ consists of whole blocks of length Q. In each block the higher d digits admit $(B-1)^d$ choices and the lowest digit admits $B/m$ choices giving $\phi=0$. This also shows that the count in (5) is integral.

Let $J=\{j+1\bmod m:j\text{ is selected by the configuration}\}$. Then $|J|=q$. Fix an **output period** $[aP,(a+1)P)⊆[S,T)$ of the configuration other than its first. For each $z∈J+U$ fix one pair j, u such that
$$
j+1+u=z+e m,\qquad e∈\{0,1\}.
$$
Let w run over the points counted by (5) in subinterval u of the period with absolute index $a-e$ of this configuration. When $e=1$ we need the previous period, which is why the first output period was discarded. Let $h=h_{j,v}$ run over the m special numbers with distinct labels in selected group j. Writing $w=(a-e)P+uD+x$ gives
$$
w+h=aP+zD+x+B^{\tau(j,v)} .
$$
Since $x<D-Q$ and $B^\tau≤Q/B<Q$, all sums fall in the intended subinterval z. This also covers the last group whose special numbers themselves exceed P.

These sums are pairwise distinct. Adding $(j+1)D$ leaves the digits modulo Q unchanged. When adding $B^\tau$ next, (4) prevents a carry at that digit, so $\phi(w+h)$ reads off the label of the special number exactly. Group j has already been fixed for z. Its label determines v, and the sum then determines w. Distinct z give disjoint subintervals. Thus each such output period contains at least
$$
 |J+U|\,mF≥\theta_k P,\qquad
 \theta_k=\max(0,1-16/k)(1-Q/D)\eta\longrightarrow1
\tag{6}
$$
numbers in $A+A$. Section 2 applies to every J, so this estimate is uniform over all configurations of the stage.

**Extending to arbitrary prefixes.** Write $e(n)=n-c_{A+A}(n)$ for the number missing.

- For $M≤n≤L$, the sums $0+I$ give $e(n)≤e(M)$.
- For $L≤n≤N_0$, the sums $(J_0∪\{0\})+I$ show that each aligned interval of length L can miss at most its first M numbers. Thus $e(n)≤(n/L+1)M$, a proportion at most $2M/L$.
- For $N_r≤n≤N_{r+1}$ discard at most the first period of each configuration encountered in $[N_0,n)$, and finally one incomplete period. Hence
$$
\frac{e(n)}n≤\frac{2M}{L}+(1-\theta_k)+\frac{(r+2)P}{n}
≤\frac{2M}{L}+(1-\theta_k)+\frac{1}{5m}.
\tag{7}
$$
The last step uses $n≥10mP(4m)^r$ and $r+2≤2(4m)^r$. Apply (7) at the endpoint $M_{k+1}$ by taking the right endpoint of the last configuration.

The right-hand side of (7) tends to 0 with k, independently of the number R of configurations. Since it holds at the end of each stage, substitute the preceding stage’s final estimate into the first part of the current stage. The three bounds give $e(n)/n\to0$. This establishes natural density 1. It leaves open whether the sumset contains every sufficiently large integer.

## 5 One colour in an arbitrary bipartition must be sparse at some scales

Fix any bipartition. In each group of $2m$ special numbers some colour occurs at least m times. Among the m groups, one colour meets this threshold in at least q groups. The list therefore includes a configuration all of whose selected special numbers have that colour. Let E be the other colour and again write $[S,T)$ for that configuration’s interval. Since summands are nonnegative, sums below T use only elements below T.

1. If both summands are below S there are at most $2S=T/(2m)$ sums.
2. If at least one summand lies in the current W and the other is below L or belongs to W for the current or an earlier configuration, the subinterval index modulo P must lie in
$$
U+(U∪\{0\})+\{0,1\}\pmod m.
$$
Terms below L include all earlier stages. This uses the common U within the stage and the fact that adding the two offsets within subintervals gives a carry of only 0 or 1. As $0∈U$, there are at most $2|U|^2$ such subinterval indices. Since T is a multiple of P, the proportion of these sums is at most $2|U|^2/m$.
3. When at least one summand belongs to the current W and the other belongs to $J_0$ or is an unselected special number, the sum satisfies $\phi=0$. In the first case the other summand is a multiple of Q. In the second it adds 1 only at a digit with coefficient 0, without a carry. Each aligned interval of length B contains exactly $B/m$ integers with $\phi=0$. Since $B\mid T$, the proportion is at most $1/m$.

E contains no selected special number, so this exhausts the possibilities. Consequently
$$
\frac{c_{E+E}(T)}{T}
≤\frac{1}{2m}+\frac{2|U|^2}{m}+\frac1m
≤\frac{3}{2m}+2^{1-8k}\longrightarrow0 .
\tag{8}
$$
At each stage at least one colour satisfies (8). Over infinitely many stages at least one colour does so infinitely often. Its self-sumset has lower density 0. This proves the theorem.

## 6 Points open to criticism and checking

| Pitfall | Safeguard |
|---|---|
| Treating bit changes as modular addition | Subtract place values as ordinary integers. U includes both signs. |
| Different configurations might need different sparse positions, contaminating a later interval with previous W | The same U works simultaneously for every J containing at least half the points. |
| Labels can recur across groups | For each target z choose one group j and recover the special number from its label within that group. |
| A carry could take W outside the configuration | Discard the first output period. The additional digit increment is controlled by $w_t≤B-2$. |
| Inferring natural density 1 merely from endpoints at each scale | Equation (7) applies to all prefixes and covers the transitions between stages. |
| The affected colour might change at each stage | One colour need only be affected infinitely often. This suffices for zero lower density. |

**Epistemological significance.** The earlier archive provided two routes that could be used separately for the same answer. Here a stronger piece of evidence can support both readings at once. This may affect judgements if one item is later withdrawn. The construction retains Pauzner’s main design, so its structural risks cannot be treated as wholly independent. If only the verification record of a particular file is withdrawn, readers can still check this section separately. Doubts about a digit argument supporting both derivations would require both to be reconsidered. What can be said depends separately on the content asserted, the specific evidence held and the grounds for withdrawal.

## 7 Formal checking and subsequent strengthening

The [integer version](../TP01/replay/common/CommonW.lean) and [real-limit version](../TP01/replay/common/AnalyticW.lean) are recorded separately. Stage k in Lean corresponds to k+1 in the text. For a full period, uncovered positions and internal losses together have an upper bound of $18/(k+1)$. Recursion over configuration endpoints then yields the stage bound $k·e(n)≤21n$. This slightly looser estimate gives the same limit as (7). The [later construction X](741-exact.md) changes the permitted translations and the rule for maximal digits and does cover every natural number. This stronger result has not been retroactively attributed to the original set in W.
