---
id: TP01-T19
type: source-audit-and-theorem
subject: "Can the two earlier constructions directly supply a uniform witness?"
depends_on: [TP01-T14]
status: "Lean 4.27 with separate checks of locations in the paper and code"
keywords: [formalisation, existential quantifier, proof reconstruction, fixed parameters, digit construction, Chinese remainder theorem]
---

# Questions about the original set require more than inspecting quantifiers

This section considers an objection that could overturn the earlier diagnosis. Even if the formal theorem requires only a separate set for each exponent, might its proof already supply one set working for all exponents?

For #12(ii) on [pp. 32–34 of the paper, v2](https://arxiv.org/pdf/2605.22763v2#page=32), the theorem puts the same set A before every positive $\varepsilon$. The immediate corollary denies a power saving uniform over all A. The proof fixes $c\in(0,1)$ before choosing the alphabet parameter m. [Version 1, pp. 31–33](https://arxiv.org/pdf/2605.22763v1#page=31), has the same order. The target of the public [Lean file](https://github.com/google-deepmind/alphaproof-nexus-results/blob/0647711a71183c1ea492ad60860776617ce1ea88/APNOutputs/ErdosProblems/erdos_12.parts.ii.lean#L762-L779) corresponds to the **corollary**, with a different construction scale. Page 34 of v2 explains that there were several proofs of the second question and one was chosen for exposition. This warns against presuming stepwise correspondence between supplement and text. Their differences alone cannot show that the authors lacked another proof.

Following [T14](14-transfer.md) write $L_d(A)$ for $\forall^\infty N,\ a(N)\ge N^{1-d}$ and $\Omega(A)$ for $\forall d>0,L_d(A)$. Here $a(N)$ counts A in $[1,N]$. The two actual constructions are checked separately. See [choices-12.json](../TP01/evidence/choices-12.json) for 12 source-file locations and 16 page locations across the two editions.

## 1 The fixed scale of the public supplement

Lines 762–779 first truncate the outer $c>0$ to $c'=\min(c,1/2)$. The local parameters in lines 421–424 are
$$
a=\lceil3/c'\rceil+1,\quad
E_i=a(i+2a)^2,\quad R_i=2^{E_i}.
$$
Note that the latter lemma’s formal parameter is also called c. The earlier expression $a=\lceil 3/c\rceil+1$ in the research log is this local formula. With the outer variable one must apply the truncation above.

The existential conclusion at line 243 states only $p_i>2$, distinctness, primality and $p_i\le2^{i+2}$. The actual Bertrand choice in lines 244–245 gives the stronger $2^{i+1}<p_i\le2^{i+2}$. Put $P_i=\prod_{j=0}^i p_j$. Lines 284–291, 637–647 and 689–704 give residue classes and intervals, amounting to
$$
A=\bigcup_{i\ge0}\{x\in[10R_i,14R_i]:x\equiv C_i\pmod{P_i}\}.
$$
Here $C_i$ is 0 modulo $p_i$ and 1 modulo all earlier $p_j$. The counting proof below does not even need this particular choice of residues. One class per block and the two-sided scale above suffice. Assertions about P separately use the actual congruence requirements.

> **Theorem T19a.** For any choice meeting the two-sided scale, any sequence of residues and $a\ge2$, put $\delta=1/(2a)$. Then $L_d(A)$ holds exactly when $d>\delta$. Allowing any positive multiplicative constant leaves the conclusion unchanged. For $d\le\delta$ there is no eventually valid positive constant lower bound. For $d>\delta$ the ratio $a(N)/N^{1-d}$ tends to positive infinity. For every d the corresponding ratio’s real-valued limit inferior is at most zero.

The last statement uses the convention assigning 0 to the real-valued limit inferior for an unbounded set of eventual lower bounds. In the extended reals one must distinguish 0 and positive infinity. See `exact_profile` in [SharpEdge](../TP01/replay/scales/SharpEdge.lean) and `measured12`, `all_fixed12` and `concrete_fixed12` in [Scale12](../TP01/replay/targets/Scale12.leaninc).

**Proof outline.** Put $\ell_i=(i+1)(i+2)/2$ and $u_i=(i+1)(i+4)/2$. The selection conditions give
$$
2^{\ell_i}\le P_i\le2^{u_i}.
$$
Each block has capacity at most $15R_i/P_i$. Consecutive values of $R_i/P_i$ at least double, so the total through block i is at most $30R_i/P_i$. At $N=R_{i+1}$ comparison with the critical target gives
$$
\log_2 a(N)<E_i-\ell_i+5,\qquad
\log_2 N^{1-\delta}=E_{i+1}(1-\delta)
$$
(Use the power bound directly for a zero count.) For any fixed positive M, when $i\ge10+2M$ the former upper bound is at most the latter quantity minus M. Thus the critical ratio tends to zero along a subsequence. Smaller d likewise admit no eventual positive lower bound. Strictly below the critical value, eventual failure can also be proved throughout $R_i\le N<R_{i+1}$. See [Capacity](../TP01/replay/scales/Capacity.lean), [Pressure](../TP01/replay/scales/Pressure.lean) and [Envelope](../TP01/replay/scales/Envelope.lean).

In the reverse direction use the public `B_seq_ncard`. Each block contains at least $4R_i/P_i-1$ elements. When $14R_i\le N<14R_{i+1}$, all members of block i are available. Compare $E_i-u_i$ with $(E_{i+1}+4)(1-d)$. The excess quadratic coefficient on the left is $ad-1/2>0$, so the bound holds eventually for $d\in(\delta,1)$. A smaller successful exponent then shows that at every $d>\delta$ the ratio tends to infinity.

**Extensional consequence.** The scale actually chosen serves the given c since $\delta<c$. Once fixed, it cannot serve every positive d. This conclusion is restricted to the specified two-sided prime scale and radius formula. The Lean existence proposition does not make its witness unique. The two-sided bounds cannot be attributed to the conclusion of `sarkozy_primes` alone.

## 2 The fixed alphabet of the paper

Fix $m\ge2$ and $b=2m+1$ and put $\theta=\log m/\log b<1$. Block k in the paper’s construction draws numbers from a family of the form
$$
x=L_k\Big(mb^{D_k}+\sum_{i<D_k}v_i b^i\Big)+R_k,\quad 1\le v_i\le m
$$
with $D_k=(k+10)^4-1$ and $L_k=\prod_{i=0}^k p_i$. A sphere condition further restricts the permitted words. In the original $R_k<L_k$ and congruences specify residue 0 modulo the current factor and 1 modulo earlier factors. To avoid relying on an unstated convention of nonnegative representatives, allow arbitrary signed integer translations and arbitrary $D_k$. Require only pairwise coprime $p_i\ge2$ and those congruences. This includes every subset of an actual sphere.

> **Theorem T19b.** Every such A satisfies $a(N)\le2bmN^\theta$ for $N\ge1$ and $a(N)=o(N^\theta)$. In particular for $d\le1-\theta$ the ratio $a(N)/N^{1-d}$ tends to 0.

**Low-digit estimate.** If $N<L_k b^h$, integers formed from two words with the same low h digits differ by a multiple of $L_k b^h$ and hence must agree within $[1,N]$. Short words can be padded with the same fixed letter. Thus a block contributes at most $m^h$. This step permits any integer translation.

**Why the blocks can be summed.** Write $P(i)=\prod_{j<i}p_j$. A positive integer x in block k is congruent to 1 modulo $P(k)$ and differs from 1 because $p_k\mid x$. Thus $x>P(k)$. If $N<P(i)b^h$, the total contribution from block i onwards is at most $2b m^h$. Induct on h. First take at most b blocks and apply the low-digit estimate. After these the product has grown by a factor of at least b, allowing a reduction to $h-1$. The required inequality is $b m^h+2b m^{h-1}\le2b m^h$. Choosing $b^r\le N<b^{r+1}$ gives the first estimate.

**Why the bound is little-o.** For any s first remove the initial $b^s$ blocks at a fixed finite cost. Thereafter $P(i)\ge b^s$ and the constant in the same estimate can be divided by $m^s$. First take s sufficiently large, then N sufficiently large. See [Printed](../TP01/replay/scales/Printed.lean), [Translations](../TP01/replay/scales/Translations.lean), [DigitTotals](../TP01/replay/scales/DigitTotals.lean) and [Fading](../TP01/replay/scales/Fading.lean).

**Direction of the bound.** This is a common upper bound for the entire class of fixed-alphabet constructions. There is no assumption that every translation legitimately gives P and no lower bound is proved for arbitrarily reduced spheres. The upper bound already excludes any fixed m as a route to a uniform witness.

## 3 Can a finite union of alternatives remedy the problem?

Every fixed construction in the two routes has a positive power loss, meaning that for some $d>0$ we have $a(N)<N^{1-d}$ for all sufficiently large N. Take finitely many such sets, take the minimum of their d values and halve it to absorb the fixed multiplier from the union. No subset can restore $\Omega$ either. The declaration `mixed` in [DigitProfile](../TP01/replay/scales/DigitProfile.lean) permits mixing the two kinds of construction. The refutation does not require the union itself to satisfy P.

**This leaves the printed theorem’s truth intact.** For Problem 12 the project changed the scale to $M_i=2^{(i+2)^3}$ while retaining suitable primes and congruence structure, then proved uniform growth afresh. See the [case of #12](../cases/12.md). Thus three things can hold together. The paper’s intended existence assertion is true, the public supplement’s target suffices for the weaker corollary and neither fixed construction itself serves as the single witness to the stronger existence assertion. Taking responsibility for the stronger claim requires stating the new scale choice and proof.
