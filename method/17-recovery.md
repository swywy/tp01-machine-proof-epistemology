---
id: TP01-T17
type: theorem-with-proof
subject: "Exactly what information is missing from a full comparison table?"
depends_on: [TP01-T16]
status: "Lean 4.27, including the distinction between minimality and absence of a coarsest encoding"
keywords: [informational sufficiency, nonunique representation, epistemology of mathematics, real-valued limit inferior, machine verification]
---

# Recoverable lower bounds and unrecoverable coefficients

Following [T16](16-magnitude.md) write $T(A)=(L_A,Q_A)$ and $r_A(n)=a(n)/\sqrt n$. Having the full table means knowing every exact response. The recovery formula below allows infinite conjunctions and does not automatically give a finite algorithm.

## 1 The threshold is coefficient 1

Given $0<p\le1$ and $m\ge2$, put
$$c(p,m)=\tfrac12-\frac{\log p}{\log m}.$$
Then for $N\ge2$,
$$
\forall n\ge N\quad r_A(n)\ge p
\quad\Longleftrightarrow\quad
\forall m\ge N\quad Q_A(c(p,m),m).
$$

Indeed, the power threshold at m divided by $\sqrt m$ equals p exactly and $n^{1/2-c(p,m)}$ is nonincreasing for $n\ge m$. In the forward direction apply the bound on the whole tail for each m. In the reverse direction read only n at starting point n. The countable choices $p=1/(i+2)$ recover $\Phi$. See [Recover](../TP01/replay/magnitude/Recover.lean).

**The threshold cannot be raised.** On the domain of admissible subsets of a set containing any admissible uniform witness, for each $p>1$ there are A and B with the same table such that the ratio for A is eventually at least p and that for B lacks even this eventual property. The construction below gives a pair with one ratio tending to infinity and the other having real-valued limit inferior 1. See `threshold_sharp` in [Dichotomy](../TP01/replay/magnitude/Dichotomy.lean). The failure extends beyond the displayed recovery formula. Every criterion depending on the table alone fails on some input.

## 2 Which dossiers permit opposite conclusions?

Fix U and require $A\subseteq U$ and P. Call $L_A(c)\leftrightarrow c\ge1/2$ the **closed critical case**. This is a condition on every real c. A single affirmative answer for $L_A(1/2)$ does not suffice. For a given table T, a pair of sets with opposite $\Psi$ exists among its realisations if and only if one realisation A is closed critical and satisfies $E(A)$. In that event the possible real-valued limits inferior are precisely
$$
\{0\}\cup[1,\infty).
$$

**Necessity.** The common table recovers $\Phi$. Opposite answers to $\Psi$ force the negative example’s ratio to tend to positive infinity. Hence $L(1/2)$ holds. If L also held for some $c<1/2$ the positive example with the same table would likewise diverge to infinity, a contradiction.

**Sufficiency and the full range of values.** Take such an A. Given $p\ge1$ and any finite prefix, choose R so late that the quota $\lfloor p\sqrt n\rfloor+1$ is met thereafter. Thin to a subset as in [T14](14-transfer.md) and restore the original members of A through R. Finite restoration leaves the normalised limit inferior unchanged. Thinning gives arbitrarily late points of quota equality, so the value is p and the ratio remains at least p after R. Taking a subset cannot make a previously false Q true. For a previously true Q the exponent must exceed $1/2$ or equal $1/2$. Restoration preserves all early judgements, and a ratio at least 1 after R protects every such true answer. The entire T is preserved. The original A yields the value 0. Whenever $L(1/2)$ is true the ratio is eventually at least 1, so a nonzero real-valued limit inferior cannot be below 1. See [Patch](../TP01/replay/magnitude/Patch.lean) and [Fibre](../TP01/replay/magnitude/Fibre.lean).

## 3 How one bit can be minimal without a unique encoding

Write $e(A)=[E(A)]$. After reading $\Phi$ from T we have
$$
\Psi=\Phi\land\neg e,\qquad e=\Phi\land\neg\Psi .
$$
Thus without other information the extra e suffices, and any supplementary information that determines $\Psi$ together with T also determines e together with T. In the presence of ambiguous tables a constant label is insufficient. One binary label suffices. Minimality here refers only to the worst-case number of labels required. It says nothing about who can obtain a true label at low cost.

Now also permit finite inspection of membership. Let G be any additional field. It suffices for the present task exactly when, given $T,G$, e is locally determined at each input by finitely many membership values. This is `recode_iff` in [Coding](../TP01/replay/magnitude/Coding.lean). Thus e still represents the least required information when comparing by decoding with free access to those queries.

Suppose instead that every sufficient field must yield a common coarsest raw field J **without inspecting membership**. No such J exists. For any k use $e(A)\leftrightarrow[k\in A]$ as a supplementary bit. A single membership query recovers e. If two sets with the same table agree on e, using e directly forces J to agree. If e differs, some membership k must differ. Their supplementary bits for this k then agree, so J must again agree. Thus J is constant on each table and by T16 cannot accomplish the task with finite membership checks. This is the conclusion of `no_raw_least`.

These distinctions limit the claim that a particular named field must be added. Minimum information requirements can be stated in terms of decoding power. There can still be many choices of field name, location and combination with freely available evidence. Whether providers should bear the cost of encoding and checking is a further normative question.
