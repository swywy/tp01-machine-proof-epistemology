---
id: TP01-T27
type: theorem-with-proof
subject: "One public lemma and radius formula admit opposite conclusions about reuse"
depends_on: [TP01-T11, TP01-T14, TP01-T19, TP01-T22]
status: "Lean 4.27, including two actual parameter routes and the criterion"
keywords: [existential proof, choice, proof irrelevance, interface, asymptotic density, technological mediation]
---

# With the radii unchanged, a different admissible choice of primes suffices

Problem 12(ii) offers three levels of material for inspection. The final theorem permits a fresh choice of counterexample for each given $c>0$. The intermediate lemma `sarkozy_primes` gives constraints on a prime sequence. The proof body of that lemma actually uses a particular selection method. We fix the first two levels and the radius formula and test what the third level can still change.

## 1 What information is fixed?

These definitions correspond item by item to lines 243–245, 329–341, 359–363, 421–424, 637–648 and 762–777 of the [original file](../cases/12.md). Take any $c>0$ and put
$$
c'=\min(c,1/2),\quad a=\lceil3/c'\rceil+1,\quad E_n=a(n+2a)^2,\quad R_n=2^{E_n}.
$$
The **public constraints** on p are terms greater than 2, pairwise distinctness, primality and $p_i\le 2^{i+2}$. Put
$$
L_n=\prod_{i=0}^n p_i,\qquad
B_n=\{x\in[10R_n,14R_n]\cap\mathbb N:
        x\equiv C_n\pmod {L_n}\},\qquad A_p=\bigcup_n B_n .
$$
Here $C_n$ is the least nonnegative integer congruent to 0 modulo $p_n$ and 1 modulo each earlier $p_i$. This study fixes that representative as a checkable choice. As the moduli are coprime, replacing it with a congruent representative leaves $B_n$ unchanged. The last observation is given on paper here. The program needs only one admissible C.

Write $\Omega(A)$ to mean that **one and the same** A satisfies $|A\cap[1,N]|\ge N^{1-d}$ eventually for each $d>0$. The bound on N may depend on d.

> **Theorem T27a.** For every p meeting the public constraints the radii above satisfy the original file’s `ValidMSeq c′ p` and the blocks satisfy `IsGoodSarkozySeq`. Each $A_p$ satisfies $P^+$, contains only positive elements and succeeds for the given c. Moreover,
> $$
> \Omega(A_p)
> \ \Longleftrightarrow\
> \forall d>0\quad L_n\le R_n^d\ \text{eventually}
> \ \Longleftrightarrow\
> \forall k\in\mathbb N\quad
> \operatorname{dens}\{i:p_i^k>2^{i+2}\}=0 .
> $$

Here density zero expressly means that for each natural m, $m\,|S\cap[0,n)|\le n$ eventually. Using $i+2$ in the threshold makes the public upper bound directly applicable in the integer proof. The resulting condition is equivalent to a vanishing proportion of large terms for each fixed positive exponential growth rate. For a reader interested only in $\Omega$ this also supplies an evidential requirement that can replace all individual block counts.

## 2 Two admissible choices

| Choice | What can be found in the original proof? | Reuse |
|---|---|---|
| Select a prime in $(2^{i+1},2^{i+2}]$. For a specified object take the largest prime up to the upper bound. | The original proof body calls a Bertrand-type lemma, giving the two-sided range. Taking the largest prime is the deterministic choice made here. | By [T19](19-choices.md) the successful parameters are exactly $d>1/(2a)$. No uniform reuse. |
| Take the ith odd prime in order, indexed from 0. | Meets every condition promised by the lemma while replacing the choice used in the proof body. | $\Omega$ holds. The same form of construction suffices for any fixed $a\ge2$. |

Both routes have exactly the same c, c′, a, radii $R_n$ and residue rule. Changing the primes changes the moduli, residues and final set. **The existential conclusion of Problem 12(ii) specifies no unique original set.** The two-sided range in the proof body describes a family of objects in the first row. The second row is a new selection here under the very same lemma constraints. Its uniform result cannot be attributed to the first row. The counts in both rows tend to positive infinity after normalisation by $\sqrt N$ and both real-valued limits inferior are 0 by the library convention used here. This also distinguishes them from [the original example for Problem 12(i)](26-named.md).

**Why the second row is slow enough.** Write $q_i$ for the ith odd prime. Repeated application of a Bertrand-type bound from 2 gives $q_i\le2^{i+2}$. More precisely $q_i\le 2(i+2)^4$. Put $x=i+2,\ n=x^4$. If there were at most $i+1$ primes up to $2n$, the full power of each prime factor in the binomial coefficient being at most $2n$ would give
$$
4^n<n{2n\choose n}\le(2n)^{i+2}
\le 2^{(4x+1)x}\le 2^{2n}.
$$
a contradiction. Hence $q_i$ is within the upper bound. Thus $\log L_n=O(n\log(n+2))$. The formal check uses integer power estimates. See `polynomial` in [Ordinals](../TP01/replay/specific/Ordinals.lean) and `slow_cheap` in [Subpower](../TP01/replay/specific/Subpower.lean).

## 3 Proof of the criterion

**First check the shared commitment.** For every p the bound $p_i\le2^{i+2}$ suffices for $L_n\le2^{(n+2)^2}\le R_n$. We have $R_0\ge100$ and consecutive intervals are strictly separated. The original `exponent_bound` uses $ac'\ge3$. Substitution of $m=n+2a$ gives
$$
(E_{n+1}+4)(1-c')\le E_n-m^2.
$$
Consequently
$$
(14R_{n+1})^{1-c'}\le R_n/L_n\le4R_n/L_n-1.
$$
This establishes `ValidMSeq` item by item. Next use `B_seq_ncard`, `B_n_props` and `sarkozy_seq_of_aux` in the original file. For repeated summands, when a and b lie in one block, $a<b$ gives $2a<2b<3a$. In different blocks the prime of the earlier block divides a but cannot divide $2b$. See `no_repeat`, `public_seq`, `dyadic_case` and `odd_case` in [RepeatedB](../TP01/replay/specific/RepeatedB.lean) and `valid` and `stage_valid` in [ValidB](../TP01/replay/specific/ValidB.lean). The lemma `cubic_strong` also proves the stronger divisibility condition for the cubic-scale set of [T14](14-transfer.md).

**Next check the moduli.** Put $r_n=R_n/L_n$. The upper bounds give $r_{n+1}\ge2r_n$ and $r_n\ge1$. Counting at most one residue class per block yields at most $15r_n$ in a block and $30r_n$ cumulatively through block n. Thus
$$
|A_p\cap[1,R_n]|\le 30r_n,\qquad
N\ge14R_n\Rightarrow |A_p\cap[1,N]|\ge r_n .
$$
Assuming $\Omega$, for any $d>0$ apply $d/2$ to obtain $L_n\le30R_n^{d/2}\le R_n^d$ eventually. Conversely, for a target $d>0$ take $u=\min(d,1)/2$. The ratio of consecutive quadratic exponents tends to 1, so $14R_{n+1}\le R_n^{1+u}$ eventually. When $14R_n\le N<14R_{n+1}$,
$$
N^{1-d}\le R_n^{(1+u)(1-2u)}\le R_n^{1-u}\le r_n .
$$
See [Interface](../TP01/replay/specific/Interface.lean) and `criterion` in [Price](../TP01/replay/specific/Price.lean).

**Finally check positions of large terms.** Write $b_k(n)=|\{i<n:p_i^k>2^{i+2}\}|$ and $M(n)=\prod_{i<n}p_i$. No increase of p is required. The jth large term has index at least $j-1$. This and the public bound on each prime give
$$
2^{b_k(n)^2}\le M(n)^{2k},\qquad
M(n)^k\le 2^{n(n+1)+k b_k(n)(n+1)} .
$$
If each fixed power of $L_n$ is eventually at most $R_n$, the left inequality and $E_n\le4a(n+1)^2$ for large n make $b_k(n)/n$ smaller than any prescribed positive constant. Conversely, $k b_k(n)\le n$ eventually, so the right inequality gives $M(n)^k\le2^{2n(n+1)}\le R_{n-1}$. Comparing each fixed integer power is equivalent to the statement for all positive real d. See `integral` in [Roots](../TP01/replay/specific/Roots.lean) and `by_frequency` in [Heavy](../TP01/replay/specific/Heavy.lean).

## 4 A refutation concerning proof values

Both rows give introduction terms for `∃ p, primeSpec p`. Suppose an ordinary Lean function F could take only a proof value of this proposition and accurately say for every introduction term whether the set obtained with its p admits uniform reuse. Proofs of the same proposition are definitionally equal, hence so are the two applications of F. Section 2 imposes opposite requirements, a contradiction. The result for this actual lemma is expressed by `two` and `no_decoder` in [ValidB](../TP01/replay/specific/ValidB.lean). It extends the general distinction in [T11](11-lean.md) to a public lemma midway through a long proof.

Reading a proof script, inspecting the source of a choice function, delivering a subtype value containing p or directly delivering a proof of $\Omega(A_p)$ each provides different input. In particular, the public script already discloses the two-sided choice. The next section distinguishes reading p term by term from receiving the global selection rule directly.
