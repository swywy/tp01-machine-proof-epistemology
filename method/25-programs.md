---
id: TP01-T25
type: theorem-with-proof
subject: "A fixed integer endpoint and finite programs"
depends_on: [TP01-T15, TP01-T20, TP01-T23, TP01-T24]
status: "Lean 4.27, main declarations TP01.Size.EndCode.demand2 and TP01.Replay.programs12"
keywords: [primitive recursion, arithmetical hierarchy, finite representation, limit computability, proof certificate]
---

# Threshold 2 remains difficult even with finitely describable objects

The range theorem for labels in [T24](24-reports.md) assumes arbitrary real parameters and an uncountable class of objects. A critic can reasonably reject its transfer to finite programs. Take a different test. Every input is a finite code. Membership is uniformly decidable by a primitive recursive procedure. The recipient knows the program specification, actual input and exact background information. The only question concerns one weak lower bound, the constant **2**.

## 1 Precise result

Take the primitive recursive set $U_0$ of [T20](20-effective.md) given by fixed primes and residue conditions, followed by the critical set $A=\mathrm{high}(U_0)$ of the same section. It satisfies P, E and $L_A(c)\leftrightarrow c\ge1/2$. Write m for the length of an initial segment of natural numbers. An admissible input family $x\mapsto B_x$ must meet the following conditions.

1. $B_x\subseteq A$ and P holds. All $B_x$ share with A the same complete comparison table T and the first m membership judgements.
2. For every $B_x$, E fails and the real-valued limit inferior is exactly 2. For every real $q\ne2$ the lower bound $H_{B_x}(q)$ holds if and only if $q<2$.
3. The predicate $(x,k)\mapsto[k\in B_x]$ is **jointly primitive recursive**. We use Mathlib’s `Primcodable` input types and `PrimrecPred`. In particular natural numbers and codes for partial recursive programs are permitted.

> **Theorem T25.** For each fixed m the decision problems expressible as $f(x)\leftrightarrow H_{B_x}(2)$ are exactly those expressible as $\exists i\,\forall j\,Q(x,i,j)$ with primitive recursive Q. One fixed family has neither a recursively enumerable positive input set nor a recursively enumerable negative input set, and admits no sequence of uniformly computable binary guesses eventually stabilising at the correct answer on each input. Two layers of pointwise stabilising judgements suffice, with primitive recursive innermost predicates.

The declaration `exact_class` in [Represent](../TP01/replay/finite/Represent.lean) gives the two-way characterisation. The stronger form of the actual diagonal example even allows the positive relation of a guess to be recursively enumerable. Fix the background and prefix length first, then obtain one family treating all inputs uniformly. There is no claim that given any admissible program one can automatically identify the background, find appropriate initial constants or synthesise this family.

## 2 Integer arithmetic suffices for the upper bound

For $n\ge1$,
$$
r_{B_x}(n)\ge2 \quad\Longleftrightarrow\quad 4n\le |B_x\cap[1,n]|^2 .
$$
It suffices to compute the count through the first n positive terms by primitive recursion. Writing n as $i+1+j$ gives the required $\exists i\,\forall j$ form. Given Q, first consider only the first a values of i and first b values of j. Ask whether some $i<a$ passes for all $j<b$. With a fixed and b tending to infinity, there are finitely many i and a counterexample for each failure eventually appears. The answer stabilises. Now let a tend to infinity for the existential response. This is `two` in [TwoGuesses](../TP01/replay/finite/TwoGuesses.lean). A diagonal with $a=b$ has no such guarantee.

## 3 Embedding any such question within the same arithmetic constraints

[T23](23-endpoint.md) appears to use infinite choice at two points. Translating these into code requires separate bounds for termination.

**Base count.** Use the quota $t(n)=\lfloor2\sqrt n\rfloor+1=\lfloor\sqrt{4n}\rfloor+1$. By E, $a(n)-t(n)$ is eventually at least $\lfloor\sqrt n\rfloor$. This ensures that the minimum future surplus starting at n is attained in
$$
n\le j<\max(L,(n+1)^2)
$$
with L a sufficiently large fixed value. The surplus at n is at most n, while at and beyond the upper endpoint it is at least $n+1$. Truncated subtraction on natural numbers also works. Thus the bounded search of [T20](20-effective.md) makes thinning, initial restoration and membership testing for the reference set C primitive recursive. See [BudgetTwo](../TP01/replay/finite/BudgetTwo.lean).

**Contact positions.** Put $D=R+2$, with K and R as in T23. Start the search for contact i at
$$
b_i=(K+i+R+3)^2.
$$
In $b_i\le j\le \max(L,(b_i+1)^2)$ seek j with $c(j)\le t(j)+R$. The minimum-surplus position of the preceding step ensures existence. As $c(j)\ge2\sqrt j$ and $c(K+i)\le K+i$ we have $c(j)\ge c(K+i)+D$. Take the largest qualifying j. Here $c(j)$ denotes the count of C. See [Schedule](../TP01/replay/finite/Schedule.lean).

**Temporary deficit.** At position n the maximum of T23 requires checking only $i\le n$. Positions, counts and positive parts all use natural-number operations. Membership in the new set uses just the counts and deficits at two consecutive positions, with membership of 0 treated separately. See [FiniteWindow](../TP01/replay/finite/FiniteWindow.lean) and [FiniteOutput](../TP01/replay/finite/FiniteOutput.lean).

**Input signal.** For each $j\le s$, if every one of the first $j+1$ proposals $i\le j$ has already met $\neg Q(x,i,k)$ for some $k\le s$, call the prefix eliminated at stage s. Trigger a signal when such a prefix is first eliminated at s. All judgements use bounded quantifiers. By [FiniteSignal](../TP01/replay/finite/FiniteSignal.lean), triggering eventually ceases exactly when $\exists i\,\forall j\,Q(x,i,j)$. Sending the signal into the deficit construction changes precisely the answer at the critical endpoint. This proves the reverse inclusion.

## 4 One process of successive revision cannot answer on every finite code

Let e serve as both input and partial recursive program. Encode $(e,t)$ as a natural number. Define
$$
D(e)\iff\exists M\,\forall k\,\forall t<k\,
  [t<M\ \lor\ \mathrm{eval}_k(e,\langle e,t\rangle)\text{ has yet to return}].
$$
Bounded simulation $\mathrm{eval}_k$ is primitive recursive. Absorbing the last bounded universal into Q places D in the class determined above. It means that from some t onwards e never returns on its own t-indexed inputs. Any actual return is seen at sufficiently large k, and a simulated return persists.

Suppose a guess predicate $G(e,t)$ has a recursively enumerable positive relation and eventually agrees with $D(e)$ for every e. Choose a program d that returns exactly when G is true. Then
$$
D(d)\iff G(d,t)\text{ is eventually false}.
$$
If $D(d)$ is true, G must eventually be true, a contradiction. If $D(d)$ is false, G is eventually false and we obtain $D(d)$ instead. Such a guess is impossible. Bounded simulation gives eventually correct computable guesses for each recursively enumerable predicate and its complement, so neither D nor its complement is recursively enumerable. See [DiagEnd](../TP01/replay/finite/DiagEnd.lean) and [TwoGuesses](../TP01/replay/finite/TwoGuesses.lean).

## 5 Constraints on machine proofs

Suppose a review channel accepts finite strings and checks mechanically whether a string is an admissible positive certificate for input e. Suppose every truly positive instance has some such certificate and no negative instance ever passes. Enumerating strings would enumerate all positive instances, contradicting the example above. The same applies to negative certificates. This is a **conditional inference** from theorem to review process. It requires uniform representation, effective checking, soundness and coverage of every corresponding instance. It says nothing about provability of a given individual instance or the inability of existing systems to handle any particular theorem. It supplies no reason to doubt a proof already checked under agreed axioms.

A further misreading must be avoided. A and the $B_x$ all have finite descriptions. Giving a program or code on paper can indeed uniquely identify the set. **Identifying it, testing membership given k and reaching a reliable conclusion about the whole tail over k** are three different tasks. This explains why more detailed provenance records have practical value without thereby yielding a universal decision procedure.

The declaration `certificate` in [FiniteVerdict](../TP01/replay/finite/FiniteVerdict.lean) combines the results. The [public integration](../TP01/replay/targets/Finite12.leaninc) calls the arithmetic proof in `concrete12` without borrowing the original APN file’s scale choice or final existence theorem. Replay with [finite_check.py](../TP01/replay/finite_check.py). See [finite.json](../TP01/evidence/finite.json) for the record.
