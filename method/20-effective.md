---
id: TP01-T20
type: theorem-with-proof
subject: "Does a finite program permit a decision within a single comparison table?"
depends_on: [TP01-T14, TP01-T18]
status: "Lean 4.27, including a primitive recursive instance and proofs of non-enumerability on both sides"
keywords: [finite description, halting problem, computability, certificate, primitive recursion]
---

# After delivery of a finite program for the set

[T18](18-cells.md) treats objects as infinite sets open to individual queries. Program text may give stronger grounds than finite membership responses. Here the input code is supplied explicitly. First show that **any ambiguous record** admits a difficult finite selection rule. Then make the background set itself primitive recursive.

## 1 Two endpoints and a finite program

Given an ambiguous class of objects, take $B\subseteq A$ as in T18. A satisfies E and B has real-valued limit inferior 1. Both match the original record. For any $B\subseteq X\subseteq A$ the following hold.

- X is infinite and satisfies P. The two endpoints agree on the membership prefix, so X does too.
- Comparisons at all starting points and powers are monotone under inclusion. As the endpoints agree, X has the same full table.
- If X agrees eventually with B then $\Psi$ holds. If it agrees eventually with A then $\Psi$ fails. A finite difference affects normalised counts by at most $O(1/\sqrt n)$ and $\Phi$ is fixed within a table.

See [Frame](../TP01/replay/code/Frame.lean) and [Stable](../TP01/replay/code/Stable.lean). Now take a program e, a direction bit b and a membership position k. Let $g(e,k)$ mean that e on input 0 has returned within budget k in Mathlib’s bounded evaluation `evaln`. Define
$$
k\in X_{b,e}\iff k\in B\ \lor\ [g(e,k)=b\ \land\ k\in A].
$$
Treat truth and falsity as the two bit values.

| Direction bit | Never halts | After halting |
|---|---|---|
| True | X equals B and $\Psi$ holds | X eventually agrees with A and $\Psi$ fails |
| False | X equals A and $\Psi$ fails | X eventually agrees with B and $\Psi$ holds |

Selection at each k requires no wait for an unbounded computation. The value of $g(e,k)$ changes at most once from false to true. Thus the guess $g(e,k)\ne b$ is eventually correct on each input with at most one revision. An enumeration of all and only positive examples would, with b fixed true, enumerate all nonhalting inputs. An enumeration of all and only negative examples would do the same with b fixed false. Both are impossible. See [Gate](../TP01/replay/code/Gate.lean), [Judgement](../TP01/replay/code/Judgement.lean) and `Frame.two_sides` and `Frame.correct_guess` in [Combined](../TP01/replay/code/Combined.lean).

At this stage it is the switching rule that is finite. For an arbitrary compatible class effective membership queries for A and B themselves have yet to be established.

## 2 Giving the background a finite program as well

**Initial set.** Take $p_i$ to be the largest prime at most $2^{i+2}$. By Bertrand’s postulate it exceeds $2^{i+1}$. Put $M_i=2^{(i+2)^3}$. Take every positive integer in $[10M_i,14M_i]$ congruent to 0 modulo $p_i$ and 1 modulo all earlier primes. Let $U_0$ be the union of the blocks. To check membership of a positive integer k it suffices to consider $i\le k$. No arbitrarily chosen representative from the Chinese remainder theorem need be invoked. The public arithmetic lemmas and the scale comparison of T14 give $P(U_0)$ and $\Omega(U_0)$. See [BasePR](../TP01/replay/code/BasePR.lean), [Canonical](../TP01/replay/code/Canonical.lean) and `concrete12` in [Code12](../TP01/replay/targets/Code12.leaninc).

**Escaping and critical.** Let $h(n)$ be the largest candidate $k\le n$ with $k^k\le n$, taking 0 when none exists. It tends to infinity but eventually lies below every fixed positive power. Thin $U_0$ minimally as in T14 with quota $h(n)\lfloor\sqrt n\rfloor$ and call the result A. Since $U_0$ contains sufficiently many members, the quota is eventually always attainable, so $r_A\to+\infty$. The thinning meets the quota exactly at arbitrarily late positions, so every $L_d$ for $d<1/2$ fails. This gives a closed critical table. For each requested prefix length m use T17 to obtain from A a B with the same prefix and real-valued limit inferior 1.

**Why the future minimum can be found effectively.** In the first thinning of $U_0$ and the second thinning of A, both quotas ensure that from some fixed L the original count minus quota is at least $\lfloor\sqrt n\rfloor$. Hence the minimum surplus from position n onwards must be attained by $\max(L,(n+1)^2)$. An infinite future search becomes bounded. L is a constant chosen for this background. No uniform way of finding L from an arbitrary black-box description is claimed. See [FiniteSearch](../TP01/replay/code/FiniteSearch.lean), [Slow](../TP01/replay/code/Slow.lean), [Controlled](../TP01/replay/code/Controlled.lean) and [FiniteFrame](../TP01/replay/code/FiniteFrame.lean).

The A and B used in the first refutation can therefore both be primitive recursive. For fixed prefix length the membership answer is jointly primitive recursive in $(b,e,k)$. A does not vary with prefix length. B changes to match the record.

## 3 Can a finite description represent the entire table for real exponents?

For closed critical A choose R so large that $r_A(n)\ge1$ for all $n\ge R$. Then
$$
L_A(c)\iff c\ge1/2,\qquad
Q_A(c,N)\iff c\ge1/2\ \land\ \forall N\le j<R,\ j^{1-c}\le a(j).
$$
Thus the finite list $a(0),\ldots,a(R-1)$ together with the formulae describes all responses for real exponents. For a rational input $c=s/(t+1)\ge0$ and $j>0$ it suffices to decide
$$
j^{\max(t+1-s,0)}\le a(j)^{t+1}.
$$
At $j=0$ treat separately the conventions of the system, $0^0=1$ and zero raised to any nonzero real power giving 0. All tail comparisons with negative c fail. See [RateCode](../TP01/replay/code/RateCode.lean) and [Compact](../TP01/replay/code/Compact.lean). A finite description does not promise effective comparison of arbitrary names for real numbers with $1/2$.

Thus there is one fixed, succinctly describable table T and one fixed primitive recursive A. Whatever prefix length of A is disclosed, the two-sided refutation of §1 can still be realised within that table and prefix. The overall declaration in the [public integration](../TP01/replay/targets/Code12.leaninc) is `TP01.Replay.actual_codes12`. One revision suffices for a **specific subfamily** here. This does not lower height 3 for the entire compatible class. Receiving code and having only membership tests are different modes of access. [T25](25-programs.md) fixes the threshold at integer 2 and goes on to exclude even a single layer of stabilising guesses.

## 4 Relation to existing research

[Hoyrup 2016](https://doi.org/10.4230/LIPIcs.ICALP.2016.108) characterises decidable and semidecidable properties given program definitions in subrecursive classes such as primitive recursive functions. The classical Rice theorem cannot directly declare every such property undecidable. [Carneiro 2019](https://doi.org/10.4230/LIPIcs.ITP.2019.12) reports the formalisation of partial recursive functions, universal functions and the halting problem in Lean. Here we directly use Mathlib’s code evaluation and theorem on non-enumerability of the nonhalting set. The contribution claimed is limited to a reduction and instance for a specific decision problem under number-theoretic and evidential constraints. No new halting theorem has been discovered. The earlier paper’s code version is not equated with the present toolchain.
