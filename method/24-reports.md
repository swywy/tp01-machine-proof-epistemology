---
id: TP01-T24
type: theorem-with-proof
subject: "Itemwise answerability and a single handover"
depends_on: [TP01-T17, TP01-T18, TP01-T23]
status: "Lean 4.27, main theorems size, uniform_iff, no_directory, closure_gap"
keywords: [local decodability, informational minimality, dominating number, pointwise stabilisation, knowledge transmission]
---

# Is there still a least account if the question is chosen after handover?

Within an ambiguous class $\mathcal C$ as in [T23](23-endpoint.md), the provider gives information G before the recipient asks $H_A(p)$ for any real p. The table T, known prefix, P and ambient U are all fixed. H asks whether the count divided by $\sqrt n$ is always at least p from some point onwards. We study **worst-case guarantees** without assigning prior probabilities to the questions.

## 1 Three quantifier orders

The information G is a function from $\mathcal C$ to any label space. Given a label one can distinguish its value exactly from all others. Write $A\sim_m B$ for agreement on membership at $0,\ldots,m-1$ and $A\equiv^G_m B$ for this agreement together with $G(A)=G(B)$. Any finite collection of checked positions fits inside a finite prefix. Using prefixes therefore imposes no restriction on the capacity studied here.

| Commitment | Exact condition |
|---|---|
| Each question answerable | $\forall p\,\forall A\,\exists m\,\forall B,\ A\equiv^G_m B\Rightarrow(H_A(p)\leftrightarrow H_B(p))$ |
| Fixed follow-up range for each question | $\forall p\,\exists m\,\forall A,B,\ A\equiv^G_m B\Rightarrow(H_A(p)\leftrightarrow H_B(p))$ |
| One follow-up supplies all answers | $\forall A\,\exists m\,\forall B,\ A\equiv^G_m B\Rightarrow\forall p\,(H_A(p)\leftrightarrow H_B(p))$ |

The last two each imply the first. Do not infer further implications merely by interchanging quantifiers. Write $G\rightsquigarrow J$ for $\forall A\,\exists m\,\forall B,\ A\equiv^G_m B\Rightarrow J(A)=J(B)$. This is local decoding relative to finite membership inspection. Taking the maximum of the two prefix lengths in successive decodings gives transitivity.

Evidence suffices when the required conclusion is uniquely determined in the input’s own local range. Recipients need not be able to find m effectively. If a finite algorithm is demanded, the negative results below still constrain it. Implementation of the positive results would require separate proof.

## 2 When is there a least summary?

Put $\sigma(A)=(E(A),v(A),H_A(v(A)))$. By T23 the third commitment is equivalent to $G\rightsquigarrow\sigma$. Moreover $\sigma$ itself meets the third commitment. Thus under this decoding relation $\sigma$ represents a least amount of information. This permits different mutually decodable representations. See `uniform_iff` in [LocalReport](../TP01/replay/edge/LocalReport.lean).

**Even for itemwise answerability alone, the actual range of labels has exactly the cardinality of the continuum.** That many labels are not sufficient in themselves. For example, supplying E, v and all answers for rational lower bounds already reaches continuum size in this class, yet gives no guarantee for an omitted irrational critical lower bound. Sufficient labels such as $\sigma$ have the same range size.

### Proof and a slightly stronger version

Allow a countable list of certificates $J_0,J_1,\ldots$ of arbitrary content, each a truth-valued predicate on the actual object. Fix this collection before choosing p. For each $p>1$ we may even require a certificate for only one response, affirmative or negative as specified by $z(p)$. Whenever an object’s response at that threshold is $z(p)$ there must be a certificate it satisfies such that every object with the same label satisfying that certificate also answers $z(p)$. Certificates can be selected separately for each p and object.

For every $p>1$, T23 supplies $A_p$ with v exactly p, E false and endpoint response $z(p)$. Let the chosen certificate number be $i_p$. Then
$$
p\longmapsto (G(A_p),i_p,z(p))
$$
is injective. If $p<q$ with identical triples, $A_q$ must answer true at p and $A_p$ false at q. Yet the shared certificate forces both to answer with the same specified sign, a contradiction. Multiplication by countably many certificate numbers and two signs cannot raise a label range strictly smaller than the continuum to continuum size. Conversely $\mathcal C$ is a class of subsets of natural numbers, with at most continuum many objects.

A finite membership record can be encoded by length m and a list of positive positions among the first m, giving countably many possibilities. Thus itemwise answerability meets the certificate requirement above. See `encode` and `cardinal` in [Certificates](../TP01/replay/edge/Certificates.lean) and `cert_each` and `size` in [LocalReport](../TP01/replay/edge/LocalReport.lean).

**Limitation.** Finite strings therefore fall short in this unbounded exact model covering every real input. If predicates may be added dynamically after handover with p as a parameter, for example by offering $H_A(p)$ itself as a callable service, the premise about the certificate collection has changed. For finitely described objects the full family needed for the injection may be unavailable. See [T20](20-effective.md) on finite code. No conclusion here concerns Shannon entropy, Kolmogorov complexity or bytes of storage.

## 3 No least summary for itemwise answerability

> **Theorem T24.** Given any sequence of candidate records $G_0,G_1,\ldots$ supporting itemwise answers, there is another record J that even provides a finite follow-up range **independent of the object** for each question, yet satisfies $J\not\rightsquigarrow G_i$ for every i. Neither the first nor the second commitment therefore admits a least record. No countable directory of candidates guarantees that every adequate record locally decodes at least one of them.

“No least” means that no adequate record is recoverable from every adequate record. It leaves open the existence of minimal elements admitting no further weakening. It also leaves room for useful fixed tables addressing finite question sets.

### Proof, step one Arrange different count growth rates within one record

Take the closed critical A satisfying E in T18. Given any growth requirement $s:\mathbb N\to\mathbb N$, T17 allows us to choose for each k another $B_k\in\mathcal C$ with
$$
A\sim_{k+s(k)} B_k,\qquad v(B_k)=k+1 .
$$
Consequently $E(B_k)$ fails. For each fixed p the answer is true for all sufficiently large k, as it is for A. But $B_k$ answers false at $p=k+2$, where A answers true. See [Sequence](../TP01/replay/edge/Sequence.lean).

### Proof, step two Merge a convergent sequence

The record $J_s$ assigns one special label to $A,B_0,B_1,\ldots$ and to all other objects assigns $\sigma$ with a different tag. For fixed p only finitely many objects under the special label answer negatively, all of them $B_k$. Each $B_k$ can be individually distinguished within this sequence and its limit A by a finite prefix. First separate it from A by a prefix, also eliminating all sufficiently late terms. Then separate it from each different object among the finitely many remaining terms. The maximum prefix length used for all negative respondents gives a uniform follow-up range for this p. For the other labels read $\sigma$ directly. Thus $J_s$ meets the second commitment.

Yet at A it cannot recover $\sigma$ in one step. After any prefix, some late $B_k$ still agrees with A in both label and prefix while differing in E. See `works` and `cannot_decode` in [QueryReport](../TP01/replay/edge/QueryReport.lean).

### Proof, step three Handle any countable directory at once

At A the candidate $G_i$ needs only some prefix length $r_i(k)$ for question $k+2$. If $J_s\rightsquigarrow G_i$ then a fixed length M suffices to decode at A. For $k\ge M$ we must have $G_i(A)=G_i(B_k)$. Yet the two objects give opposite answers to $k+2$, so
$$
r_i(k)>k+s(k)\ge s(k).
$$
Thus the length functions of any candidate family covering all $J_s$ must form a dominating family under eventual domination. For countably many candidates, decode k into a pair $(i,j)$ of natural numbers and put $s(k)=r_i(k)$. Each row i gives equality at unboundedly many k, a contradiction. See `rate_lower`, `rate_exists`, `no_directory` and `no_least` in [Directory](../TP01/replay/edge/Directory.lean).

More generally the index set of any such family must be at least as large as the classical dominating number $\mathfrak d$. Here $\mathfrak d$ is the minimum size of a dominating family in $\mathbb N^\mathbb N$ for the relation of eventual inequality. Adding one pointwise shows that eventual weak and eventual strict domination have the same minimum size. The Lean proof reaches existence of the dominating family and the countable diagonal contradiction. The cardinal statement follows by definition. Attainability of the bound has not been proved and the continuum hypothesis was not used.

## 4 What step is missing when each question is always answerable?

In this class $L(1/2)$ holds, so $\Psi\iff\neg E$. Also
$$
\Psi(A)\iff \exists k\in\mathbb N,\ \neg H_A(k).
$$
On the right $\neg H_A(k)$ is monotone in k. A provider capable of answering itemwise can answer these questions separately. Reading the truth values of the negations as k increases gives $\Psi$ as a pointwise stabilising limit. If E is locally decodable already, the height is 0. Otherwise it is exactly 1. The $J_s$ above genuinely needs one layer. See `dichotomy` and `closure_gap` in [Closure](../TP01/replay/edge/Closure.lean).

This reveals no error in universal instantiation or deductive closure in classical logic. The recipient in the counterexample can make separate follow-up checks for each selected question. Moving from “each answer can be obtained when requested” to “the conjunction of all the answers or its negation is already in hand” adds an infinite aggregation step. Reviewing the argument’s reliability requires asking who performs this step and whether the reader is entitled to cite the aggregate proposition directly.

## 5 Public instance and attribution

In [Edge12](../TP01/replay/targets/Edge12.leaninc), `TP01.Replay.after12` connects T23 and T24 to the public arithmetic lemmas for [#12](../cases/12.md) and the uniform scale in this project. It gives an instance with the same U and A for every prefix length. Mathematically this supplies another family of compatible objects. No identification of the original public authors’ object with any particular $B_k$ is claimed and T23 and T24 are not attributed to them. The verification entry point is [edge_check.py](../TP01/replay/edge_check.py) and the machine record is [edge.json](../TP01/evidence/edge.json).
