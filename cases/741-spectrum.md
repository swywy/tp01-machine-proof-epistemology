---
id: TP01-C741-S
type: companion-proof
status: analytic-proof
scope: "Finite partitions of the published counterexample A only. The general lower-density proposition is outside the scope."
language: en-GB
keywords: [epistemology of mathematics, additive combinatorics, lower asymptotic density, counterexample, explanatory scope]
---

# Which reading can a counterexample refute?

## 1 The object, earlier results and the present contribution

Take the natural numbers to start at 0 and write $c_E(N)=|E∩[0,N)|$, $ℓ(E)=\liminf c_E(N)/N$ and $u(E)=\limsup c_E(N)/N$. Positive natural density requires the limit to exist and exceed zero. Problem 741(i) asks whether, if $A+A$ has some kind of positive density, $A$ can be partitioned into two parts such that the self-sumset of each meets the same requirement.

**Existing object.** Let $B_1$ consist of the nonnegative integers using only digits 0 and 1 in base 4, let $B_2=2B_1$ and put $B=B_1∪B_2$. Set $X_k=4^{3^k}$, $C=⋃_{k≥0}[X_k,10X_k)∩ℕ$ and $A=B∪C$. This is [SandorA in the AlphaProof Nexus file, lines 79–96](https://github.com/google-deepmind/alphaproof-nexus-results/blob/0647711a71183c1ea492ad60860776617ce1ea88/APNOutputs/ErdosProblems/erdos_741.parts.i.lean#L79-L96). A variable name does not establish historical attribution. Splitting each base-4 digit into its low and high bits gives a unique representation of each $n$ as $b_1+b_2$ with $b_j∈B_j$. Hence $A+A=ℕ$. [Lines 1480–1504](https://github.com/google-deepmind/alphaproof-nexus-results/blob/0647711a71183c1ea492ad60860776617ce1ea88/APNOutputs/ErdosProblems/erdos_741.parts.i.lean#L1480-L1504) of that file use this set to refute the positive natural-density version. A [separate file for the upper-density version](https://github.com/google-deepmind/formal-conjectures/blob/9d492049e42167b0d2fd58a9e91da3bf160172b5/FormalConjectures/ErdosProblems/741.lean#L228-L238) gives an affirmative answer.

**Derivation in this study.** The argument below retains the digit decomposition and widely spaced scales, adding a count for multiple colours and a converse construction. The public file’s B_partition_alpha_bound gives $α_1+α_2≤1-α_1α_2$ for two natural densities assumed to exist. The next proposition assumes only lower limits and describes all attainable lower-density vectors for this fixed set. No claim to priority is made. The scopes of proof and independent computation are listed separately.

> **Proposition S.** Fix an integer $r≥2$. As $A=A_1⊔⋯⊔A_r$ runs through all labelled partitions, the vectors $d_i=ℓ(A_i+A_i)$ range over precisely those satisfying $d_i≥0$ and $\sum_i\sqrt{d_i}≤1$. Every such vector can be realised with the additional requirement $u(A_i+A_i)=1-3(1-d_i)/94$ for all i. In particular, $\max\min_i d_i=1/r^2$.

The equality for upper density is attainable by construction. No optimality is asserted for it. Every colour can receive infinitely many elements.

## 2 Necessity

Fix $k≥1$ and write $m=3^k$, $X=4^m$, $M=2^m=\sqrt X$ and $Y=10X^{1/3}$. Each $B_j∩[0,X)$ has exactly $M$ elements. Let

$$
p_i(k)=|A_i∩B_1∩[0,X)|/M,\qquad q_i(k)=|A_i∩B_2∩[0,X)|/M .
$$

Each vector sums to 1. Although both digit sets contain 0, the denominator and normalisation are taken separately for each digit set, and each is still partitioned.

Consider the sums in $A_i+A_i$ below $X$. By nonnegativity both summands are below $X$. Cross-sums with one term from $B_1$ and one from $B_2$ number at most $p_iq_iX$. The digits of $B_1+B_1$ use only 0, 1 and 2, giving at most $3^m$ sums. The set $B_2+B_2=2(B_1+B_1)$ likewise contributes at most $3^m$. All other sums involve elements of earlier dense intervals. Since $X_{k-1}=X^{1/3}$, those elements all lie in $[0,Y)$. Pairing earlier intervals with digit sets in either order and with one another gives at most $4YM+Y^2$ sums in total. Overlap merely loosens the bound.

$$
\frac{c_{A_i+A_i}(X)}X≤p_i(k)q_i(k)+ε_k,
\qquad ε_k=\frac{2·3^m+4YM+Y^2}X\to0 .
$$

Take a common convergent subsequence along which $(p(k),q(k))\to(p,q)$. Then $d_i≤p_i q_i$ and Cauchy–Schwarz gives

$$
\sum_i\sqrt{d_i}≤\sum_i\sqrt{p_iq_i}≤
\sqrt{\bigl(\sum_i p_i\bigr)\bigl(\sum_i q_i\bigr)}=1.
$$

Only the estimates for all colours are taken on a common subsequence. Their lower limits need not be attained along a single subsequence.

## 3 Choosing probability vectors for a given lower-density vector

Let $s=\sum_i\sqrt{d_i}≤1$. We seek nonnegative vectors $p,q$ each summing to 1, with $p_iq_i=d_i$. Probability vectors here are simply nonnegative weights. The construction uses no randomness.

1. If $s=0$, concentrate $p,q$ on two different coordinates respectively.
2. If $s>0$ and some $d_j=0$, set $p_i=\sqrt{d_i}/s$ and $q_i=s\sqrt{d_i}$, then add $1-s^2$ to $q_j$. Coordinate products are unchanged.
3. If all $d_i>0$, consider $g(p)=\sum_i d_i/p_i$ on the open simplex. At $p_i^*=\sqrt{d_i}/s$ we have $g(p^*)=s^2≤1$. From that point follow a line segment towards a boundary point with one coordinate zero and all others positive. Then $g$ tends to infinity. Continuity gives a point with $g(p)=1$, including the case of equality at the start. Take $q_i=d_i/p_i$.

For two colours one could also take $p_1,q_1$ to be the roots of $z^2-(1+d_1-d_2)z+d_1=0$. The general argument avoids checking the roots separately.

## 4 Colouring the digit sets

For $b∈B_1$ write $b=\sum_{j≥0}e_j4^j$ with $e_j∈\{0,1\}$, only finitely many of them nonzero. Take $θ_1(b)=\sum_j e_j2^{-j-1}$. For $b∈B_2$ take $θ_2(b)=θ_1(b/2)$. Partition $[0,1)$ successively into left-closed, right-open intervals $I_i$ of lengths $p_i$, and separately into $J_i$ of lengths $q_i$. Initially colour the two kinds of numbers according to their respective intervals. If 0 receives two colours, fix either one. This affects few sums, as quantified below.

Take the unique decomposition of any $n$ as $b_1(n)+b_2(n)$. If $I,J$ are elementary dyadic intervals of precision $h$, the conditions $θ_1(b_1(n))∈I$ and $θ_2(b_2(n))∈J$ prescribe exactly the lowest $h$ base-4 digits of $n$. They thus specify one residue class modulo $4^h$, of density $4^{-h}=|I||J|$. Add over finitely many disjoint elementary rectangles. Every rectangle $I_i×J_i$ can be approximated from inside and outside by unions of this kind, with the area difference tending to zero as $h$ increases. First fix $h$ and take upper and lower limits over all $N\to∞$, then let $h\to∞$. This gives natural density $p_iq_i$ of same-colour cross-sums. It does not rely on sampling only at $4^m$.

Reassigning zero changes at most the cross-sums involving zero. We have $|B_j∩[0,N)|=O(\sqrt N)$ by bounding $N$ between adjacent powers of 4. Thus the cross-sum density is unchanged. Each final $A_i+A_i$ contains these sums, giving lower density at least $d_i$. On the other hand, below $X=4^m$ the $θ_j$ values of each digit set are precisely the uniform grid $a/2^m$ for $0≤a<2^m$. Reassigning zero affects only one value. Thus $p_i(k)\to p_i$ and $q_i(k)\to q_i$. The bound in §2 gives a limit superior along this subsequence of at most $d_i$, so the lower density is exactly $d_i$.

## 5 Assigning the remaining dense intervals in turn

Give all elements of $[X_k,10X_k)∖B$ to colour $1+(k\bmod r)$. The intervals are pairwise disjoint since $X_{k+1}=X_k^3>10X_k$. Infinitely often each colour receives a finite set $T$ of size at least $9X_k-O(\sqrt{X_k})$. Any nonempty finite set of integers $T=\{t_1<⋯<t_m\}$ has at least $2m-1$ distinct self-sums. Take $t_1+t_1$ through $t_1+t_m$ and then $t_2+t_m$ through $t_m+t_m$. Here $T+T⊂[2X_k,20X_k)$. Thus these sums already cover that interval apart from $O(\sqrt{X_k})$ points.

Fix any element $t$ of that colour. When $X_k>t$, translating $T∩[X_k,2X_k-t)$ by $t$ gives at least $X_k-t-O(\sqrt{X_k})$ new sums in $[X_k,2X_k)$. Section 4 also gives $(d_i+o(1))X_k$ sums in $[0,X_k)$. These three regions are disjoint. Dividing by the total length at $20X_k$ gives upper density at least $(19+d_i)/20$. All ways of assigning earlier intervals are already covered by the uniform error term of §2. This proves the result for lower-density vectors and a lower bound on upper density.

### 5.1 Exact upper density under the specified colouring

We now establish a further **attainable value**. The limit superior is computed only for the colouring constructed here. No claim is made that it maximises this quantity over all colourings with given lower densities. The target is

$$
u(A_i+A_i)=1-\frac3{94}(1-d_i).
$$

To treat the case $p_i=0$ uniformly, allow a few reassignments of colours. For $k≥1$ write $X=X_k$. In $B_1$ give both $16X$ and $(64X-1)/3$ to the colour receiving the dense interval in this round. Their base-4 digits are all 0 or 1 and they lie in $[X,X_{k+1})$. Different rounds cannot conflict. In $[0,N)$ this modifies only $O(\log\log N)$ points, changing at most $O(\sqrt N\log\log N)=o(N)$ cross-sums. The cross-sum densities of §4 and all lower densities thus remain unchanged.

**Attaining the proposed limit.** Apart from $o(X)$ gaps, the preceding argument already covers $[X,20X)$. Translate $T$ by $16X$ and by $(64X-1)/3$. The two intervals of length $9X$ begin at $17X$ and approximately $22\frac13X$. They overlap and extend to $\lfloor94X/3\rfloor$, with only $O(\sqrt X)$ points missing in each. Hence at $N=\lfloor94X/3\rfloor$ the count for that colour’s self-sumset is $d_i X+N-X+o(X)$. Each colour takes its turn infinitely often. For the two-colour residue colouring in the next section, the first colour can use $16X,(64X-1)/3-1$ directly and the second $16X+1,(64X-1)/3$. These pairs already have the respective colours, and shifting an endpoint by 1 does not affect the limit. The two-colour example requires no recolouring.

**Ruling out a higher limit.** Given any sufficiently large $N$, choose $X=X_k≤N<X_{k+1}$. Sums below $N$ fall within the following cases.

- Only digit sets are used. For each colour the cross-sums in an arbitrary prefix $[0,n)$ number $d_i n+o(n)$. The self-sums of the two individual digit sets contribute in total at most $O(N^{\log_4 3})=o(N)$ numbers in $[0,N)$.
- Elements of earlier dense intervals are used without using the current interval. The method of §2 gives a total of at most $O(X^{1/3}\sqrt N+X^{2/3})=o(N)$. As $N≥X$, the estimate is uniform in the chosen $N$.
- At least one summand comes from the current interval $[X,10X)$. Even allowing the whole interval, these sums cannot fill the gaps below.

Sums of the third kind necessarily avoid $[0,X)$. They also avoid $[94X/3,33X)$. If the other summand is below $32X$, it is at most $(64X-1)/3$ when from $B_1$, at most $2(16X-1)/3$ when from $B_2$, and below $10X$ when from a dense interval. In all three cases adding an element of the current interval gives a sum below $94X/3$. If the other summand is at least $32X$, the sum is at least $33X$.

Moreover, for any $H=4^j≥64$, sums of the third kind avoid
$$
[(10+2H/3)X,(H+1)X).
$$
Indeed, any digit-set element below $HX$ is at most $2(HX-1)/3$ and any available dense-interval summand is below $10X$. Elements of larger dense intervals are already at least $N$, so cannot contribute to sums below $N$. Each gap above is understood to be intersected with $[0,N)$.

Within $[0,N)$ we can always select at most two of these gaps of total length at least $3N/94-O(1)$. Check the ranges separately.

1. When $N≤94X/3$ take $[0,X)$ alone.
2. When $94X/3<N≤33X$ take $[0,X)$ and $[94X/3,N)$. The ratio of their total length to $N$ increases from $3/94$.
3. When $33X<N<65X$ take both of the first two gaps in full. Their total length $8X/3$ exceeds $3N/94$.
4. When $N≥65X$ take the largest power of 4, $H=4^j$, satisfying $(H+1)X≤N$. Then $N<(4H+1)X$ and the last kind of gap has length $(H/3-9)X$. For $H≥64$ we have $(H/3-9)/(4H+1)>3/94$.

Write $G$ for the union of the selected gaps. For at most two intervals one can subtract prefix counts, so the number of cross-sums there is $d_i |G|+o(N)$. For any prefix error $e(n)=o(n)$ we have $\max_{n≤N}|e(n)|=o(N)$, by separating off finitely many fixed small $n$ and applying the definition to the rest. Including the remaining errors for the first two kinds gives

$$
c_{A_i+A_i}(N)≤N-(1-d_i)|G|+o(N)
≤N\bigl(1-\tfrac3{94}(1-d_i)\bigr)+o(N).
$$

This proves the required reverse bound. The shorter argument in §5 suffices for the original epistemological counterexample. This section also shows why even a rather high subsequential limit requires a separate proof of equality to the limit superior.

## 6 Returning to two distinct knowledge claims

**A simple optimal example.** For two colours take $p=q=(1/2,1/2)$. Give numbers in $B$ congruent to 0 modulo 4 to the first colour and those congruent to 1 or 2 to the second. The first self-sumset covers every $4n$ and the second every $4n+3$. Both lower densities equal $1/4$ and both upper densities equal $367/376$. Neither natural density exists. The bound $\sum\sqrt{d_i}≤1$ rules out a higher common lower bound. For $r$ colours take $p_i=q_i=1/r$ to attain $1/r^2$ simultaneously.

**Why no partition can yield two positive natural densities.** Assume the natural densities of the self-sumsets exist and denote them by $α_i$. Within each interval $[X_k,10X_k)$ write $T_i$ for the part of each colour in the partition. Each $T_i+T_i$ lies in $[2X_k,20X_k)$. Counting separately by colour and then adding gives

$$
\sum_i \big[c_{A_i+A_i}(20X_k)-c_{A_i+A_i}(2X_k)\big]≥18X_k-r.
$$

Sumsets of different colours may overlap. The inequality sums counts by colour. Divide by $18X_k$ and pass to the limit to get $\sum_i α_i≥1$. Section 2 also gives $\sum_i\sqrt{α_i}≤1$, so exactly one $α_i$ is 1 and all others are 0. This contradicts positivity for every colour. This step reuses the main idea of the public counterexample.

**Epistemological consequence.** For the same $A$, no partition gives “two positive natural densities”, yet a specific partition gives “two positive lower densities”. Retaining the construction details of the counterexample carried in a single piece of code lets us test whether its negative answer can be transferred between readings. The argument blocks this particular route only. There is in fact [another counterexample](741-lower.md) for the lower-density version. Failure in one reading of a counterexample to the general statement in another does not imply that the general statement is true in the former.

## 7 Levels of evidence and checks

- Sections 2–5 give the analytical derivation in this study. The object in §1 and the idea of the natural-density counterexample in §6 come from existing materials. Names used in code cannot establish priority.
- The accompanying `verification/finite_cases.py` checks finite digit calculations, the residue partition, exact counts for selected prefixes and inequalities. See also [automaton design and results](741-automaton.md). Finite output does not prove a limit.
- Rechecking public machine proofs target by target concerns only the propositions listed for each. **No claim is made to have formalised the entire attainable region for finitely many colours given here.**
- Attempts at refutation should prioritise approximation of arbitrary rectangles, reassignment of the initial zero, the $o(X)$ count for old intervals and averaging by colour. A counterexample at any of these four steps would require narrowing the claim.
