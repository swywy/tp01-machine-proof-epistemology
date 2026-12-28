---
id: TP01-T14
type: theorem-with-proof
subject: "Changing witnesses, changing exponents and transferring existential conclusions"
status: "Lean 4.27 checks the general part. See cases/12.md for connections to public materials."
depends_on: [TP01-T9, TP01-T11]
keywords: [quantifier order, witness transfer, real-valued limit inferior, autoformalisation, formal semantics]
---

# Why a proof can continue even though the same set cannot be reused

## 1 Common notation

T14–T22 examine one body of public materials. The [sources and scope of review](../cases/12.md) are listed separately. Let $A\subseteq\mathbb N$ and $a(n)=|A\cap[1,n]|$. Write $P(A)$ to mean that A is infinite and that whenever $u,v,w\in A$, $u<v,w$ and $u\mid v+w$, we have $v=w$. Positivity of members can be required separately. Removing zero leaves all counts unchanged. The property $P$ is inherited by infinite subsets.

| Name | Requirement | Lean |
|---|---|---|
| $Q_A(c,N)$ | $\forall n\ge N,\ n^{1-c}\le a(n)$ | `tail` |
| $L_A(c)$ | $\exists N\,Q_A(c,N)$ | `largeFor` |
| $\Omega(A)$ | $\forall c>0\,L_A(c)$ | `allExponents` |
| $\Phi(A)$ | For some $p>0$, eventually $a(n)/\sqrt n\ge p$ | `ample A root` |
| $\Psi(A)$ | $\liminf a(n)/\sqrt n>0$ in the real type | `finitePos A root` |
| $E(A)$ | $a(n)/\sqrt n$ tends to $+\infty$ | `escapes` |

The formal definitions allow $n,N$ to be zero. Division and real powers use the total operations of the mathlib version here, with $0/0=0$ and $0^0=1$. Eventual properties are insensitive to a finite initial segment. Pointwise comparison tables may not silently omit it. Exponents are real. In T14–T22, $\Omega$ denotes the uniform power requirement, unrelated to the local symbol for a scenario set in T9.

## 2 An easily overlooked type choice

In the extended reals, a sequence tending to positive infinity has limit inferior positive infinity. The public declaration checked here uses the reals. For a real sequence $u$ put $D=\{p:\text{eventually }p\le u_n\}$. The library’s real-valued limit inferior is the real supremum of $D$. If $D$ is unbounded above, real `sSup` takes the default value zero. The definitions give

$$
0<\liminf_{\mathbb R}u
\iff (\exists p>0\ \text{eventually }p\le u_n)
\land(\exists C\ \text{arbitrarily late }u_n\le C).
$$

A positive supremum requires that $D$ contain a positive number and be bounded above. If an upper bound is $C$ the sequence cannot eventually exceed $C+1$. Conversely, a bound attained or undershot arbitrarily late bounds every eventual lower bound from above. Thus $\Psi=\Phi\land\neg E$. See `positive_real_iff` and `fixed_iff` in [RealPos](../TP01/replay/profiles/RealPos.lean). This is a consequence of the type convention. Divergence to positive infinity still supports a positive lower bound in familiar analytical formulations.

The assumption $L_A(1/4)$ alone gives $a(n)/\sqrt n\ge n^{1/4}$ eventually. Any such A therefore makes $\Phi$ true and $\Psi$ false. The next question is whether A contains a different object that remains admissible.

## 3 Thinning to a prescribed lower bound

For any nondecreasing natural-number target $t(n)$ put $h(n)=(a(n)-t(n))_+$ and $d(n)=\min_{j\ge n}h(j)$. Retain from A all positive members k satisfying $d(k-1)=d(k)$. Keep zero too if present. The count of the resulting B is

$$
b(n)=a(n)-d(n)\ge \min(a(n),t(n)).
$$

**Proof.** The function $d$ is nondecreasing. If dropping the current term raises the future minimum, that term must attain the minimum. Since $t$ is nondecreasing, $h(n+1)-h(n)$ is then at most the membership bit of A at $n+1$. Thus each increase of $d$ is exactly one and occurs only at a deleted member. This proves the equality. For every starting point n some j at or beyond n attains $d(n)$. There $d(j)=h(j)$ and the bound above becomes an equality. If $C\subseteq A$ also meets the same quota everywhere, $a(n)-c(n)$ is nondecreasing and from n onwards each term is bounded above by the corresponding h. The difference at n is therefore at most $d(n)$. Hence B simultaneously minimises the counts of all prefixes.

Suppose a nondecreasing weight $w$ tends to positive infinity and $a(n)\ge p w(n)$ eventually for $p>0$. Take $t(n)=\lfloor p w(n)\rfloor$. The required integer lower bound, capped by the available count, is met everywhere and equality occurs arbitrarily late, so $\liminf_\mathbb R b(n)/w(n)=p$. B is infinite. Conversely, a subset with such a positive limit inferior supplies an eventual positive lower bound for A. See [Thinning](../TP01/replay/profiles/Thinning.lean) and [CountLimit](../TP01/replay/profiles/CountLimit.lean). This thinning looks ahead to a future minimum and cannot directly serve as an online algorithm. [T20](20-effective.md) gives a computable special case.

**First conclusion.** At the level of existence $\exists A(P(A)\land\Phi(A))$ and $\exists A(P(A)\land\Psi(A))$ are equivalent. Given $L_A(1/4)$ one can even choose, for each prescribed positive number, a proper subset whose positive limit inferior equals that number. The source and argument for the transformation are reusable. The original A necessarily lacks such a real-valued limit inferior. See `transform` in [Power12](../TP01/replay/profiles/Power12.lean).

## 4 Why treating every exponent separately still leaves a gap

Fix $0<q<1$. In a source satisfying the requirement for some exponent smaller than q, thin with $w(n)=n^{1-q}$ to obtain ratios of limit inferior 2 and $1/2$ respectively. For the first set $L(c)$ holds precisely when $c\ge q$ and for the second precisely when $c>q$. For $c>q$ a positive lower bound is amplified by $n^{c-q}$, whereas success at $c<q$ would force the ratio at q to escape to infinity. This deals with inclusion and exclusion of the endpoint as well.

Suppose an admissible source U satisfying $\Omega$ is already available. For each $c>0$ deliver the first set $F_c$ for $q=\min(c,1/2)$. Each qualifies. For any nonempty finite combination $\bigcup_{c\in S}F_c$ the threshold is still $\min_{c\in S}q$ and no subset satisfies $\Omega$. The proof uses monotonicity of the counts. The total count is at most $|S|$ times the count for the best threshold. A constant factor cannot overcome a strict power gap. There is no need to assume that the thinned sets themselves are ordered by inclusion. By contrast the coordinated choices satisfy $\bigcup_{j\ge0}F_{1/(j+1)}=U$ since every finite prefix is eventually retained intact.

More precisely, given finitely many exponents and any finite membership prefix, q can be chosen small enough for $F_q$ to preserve the truth values of all those $L$, the real-valued limit inferior for each positive exponent queried and the given prefix. It still fails $\Omega$. Zero and negative exponents both fail under P, since the first three positive integers cannot all belong to A. See [Panel12](../TP01/replay/profiles/Panel12.lean), [Union12](../TP01/replay/profiles/Union12.lean) and [Probes12](../TP01/replay/profiles/Probes12.lean). This test as yet permits no additional checks at arbitrary starting points. See [T15](15-limits.md).

## 5 Further grounds in the actual materials

Given only the final public theorem of Problem 12(ii), classical negation of quantifiers gives $\forall c>0\,\exists A(P(A)\land L_A(c))$. This already suffices to complete §3. These quantifiers alone yield no common witness for $\exists A(P(A)\land\Omega(A))$.

If the congruence and counting lemmas in the file are available, put $M_i=2^{(i+2)^3}$. Place block i in $[10M_i,14M_i]$ with modulus length at most $2^{(i+2)^2}$. Take the class congruent to zero modulo the current modulus and one modulo all earlier moduli. Blocks are strictly separated. Within one block, if u is smaller than both other numbers their sum lies strictly between $2u$ and $3u$. If a later block contributes, the sum has residue one or two modulo the current modulus whereas u has residue zero. Each block contributes at least $2^{k^3-k^2}$ items with $k=i+2$. For $0<c\le1$, when $kc\ge12$,

$$
((k+1)^3+4)(1-c)\le k^3-k^2.
$$

Hence the preceding block already supplies what is needed up to the upper endpoint of the next. The case $c>1$ follows from $c=1$. The scale is independent of c. See [Cubic12](../TP01/replay/profiles/Cubic12.lean), [Uniform12](../TP01/replay/profiles/Uniform12.lean) and [the U12 integration file](../TP01/replay/targets/U12.leaninc). This step changes the construction. For the reach of the two original fixed-parameter routes see [T19](19-choices.md). Public discussion records stronger orders of magnitude as well. No priority for proving existence is claimed here.
