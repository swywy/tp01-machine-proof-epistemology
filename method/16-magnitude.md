---
id: TP01-T16
type: theorem-with-proof
subject: "Two exact records serve opposite purposes on the same family of sets"
depends_on: [TP01-T14, TP01-T15]
status: "Lean 4.27, connected to auxiliary lemmas from the public materials"
keywords: [machine verification, epistemic dependence, order of magnitude, informational sufficiency, limits]
---

# An entire additional table of correct answers may save no layers

Retain P and $\Omega,\Phi,\Psi,E$ from [T14](14-transfer.md). Write $r_A(n)=a(n)/\sqrt n$ and $v(A)=\liminf_{\mathbb R}r_A(n)$. Denote by $T(A)$ the **truth values of Q and L** for every real exponent and every natural starting point. The table contains no raw pointwise counts, margins over thresholds or proof texts. Write $D(A)=(v(A),E(A))$, with $E$ indicating that the ratio tends to positive infinity.

## 1 Two distinct requests for checking

For any U containing a uniform witness to P and $\Omega$, restrict to $A\subseteq U,P(A)$. The table gives minimum heights as defined in [T15](15-limits.md). At each bottom-level judgement the supplementary information may be taken as a whole, allowing any function of it without charging processing costs. Membership queries remain available throughout.

| Information visible at the bottom level | Judge $\Omega$ | Judge $\Psi$ |
|---|---:|---:|
| Finite membership inspection | 3 | 3 |
| Also finitely many Q queries | 2 | 3 |
| Also finitely many Q and L queries | 1 | 3 |
| Entire T delivered at once | 0 | 3 |
| D delivered at once plus finite membership inspection | 3 | 0 |
| D delivered at once plus finite membership and Q queries | 2 | 0 |
| D delivered at once plus finite membership, Q and L queries | 1 | 0 |

See `contrast_of` and `global_contrast` in [Dual](../TP01/replay/magnitude/Dual.lean) and `actual_difference12` in the [public integration](../TP01/replay/targets/Magnitude12.leaninc). On the same domain an exact record for deciding one question may leave a closely related judgement no easier. This compares no software speeds and does not equate withholding an unsupported assertion with denying it.

## 2 Why even the whole of T falls short

**Upper bound.** For real-valued limit inferior, $\Psi=\Phi\land\neg E$. The first conjunct can be expressed by $\exists i,N\,\forall t\,[d_i\le r_A(N+t)]$ and the second by $\exists j\,\forall N\,\exists t\,[r_A(N+t)\le j]$, with j a natural number. Each atomic formula inspects only finitely many memberships. Taking stabilising limits from the inside out and then conjoining takes at most three layers. See [Bounded](../TP01/replay/magnitude/Bounded.lean).

**Lower-bound construction.** Start with a uniform U, so $r_U(n)\to\infty$. This growth condition alone suffices for the block construction here. For each row i thin a subset in advance so that its count normalised by the square root has limit inferior $i+3$. Again use a pairing of rows and columns to schedule disjoint intervals. Let $d_t=1/(t+2)$. At step t with row index i impose the following guarantees.

1. With the signal off, the normalised count ratio throughout the block is at least $t+2$.
2. With the signal on, retain in the block only the thinned set for row i. The ratio throughout the block is at least $i+3-d_t$. At the endpoint it is bounded above by $i+3+d_t$ and is strictly below the standard of the power test with $c=1/2-d_{t+1}$.
3. After the first starting point the ratio is at least 2 regardless of the signal. Earlier memberships agree with U. Each output membership depends on finitely many signal bits.

These conditions follow jointly from $r_U\to\infty$, arbitrarily late low points in the thinned sets and eventual dominance of fixed constants by a higher power. See [Size](../TP01/replay/magnitude/Size.lean), [Bands](../TP01/replay/magnitude/Bands.lean) and [Mass](../TP01/replay/magnitude/Mass.lean). When row indices grow with the stages, slack must be secured anew at each stage. One cannot claim a single fixed starting point controls all rows.

Force column zero of every row to light up once. This gives every input infinitely many signals without changing whether individual rows light up repeatedly. Then for $c<1/2$ every Q is false. For $c\ge1/2$ every sufficiently late comparison passes and all early memberships agree, so each Q is likewise the same across inputs. L follows from Q. The entire table is now fixed for every input.

If each row lights up finitely often the ratio tends to infinity and the real-valued limit inferior is 0. Otherwise let i be the least row lighting up repeatedly. Lower rows eventually stop. All late ratios are at least $i+3-o(1)$, while signals on row i return arbitrarily late to values no greater than $i+3+o(1)$. Thus the limit inferior is exactly $i+3$. See [Peaks](../TP01/replay/magnitude/Peaks.lean) and [Readings](../TP01/replay/magnitude/Readings.lean) for the exact calculation.

Inserting the three-quantifier signals of T15 makes $\Psi$ simulate exactly the negation of the original three-quantifier judgement. Height is closed under negation. If giving the entire table to the recipient reduced the height to two, this family of inputs with fixed table would solve the diagonal example of T15 at height two. The lower bound is therefore three. See [SameTable](../TP01/replay/magnitude/SameTable.lean) and [Unchanged](../TP01/replay/magnitude/Unchanged.lean).

## 3 Why the converse also falls short

Shift each row of the T15 simulation one place back so that row zero never lights up. The joint requirement of finitely many disturbances per row is unchanged, yet all outputs now meet the eventual standard at $d_1=1/3$, so $r_A\to\infty$. Thus D is constantly “zero, tends to positive infinity”. At each level the additional observations remain locally determined by finite input prefixes. Providing D excludes none of the inputs making $\Omega$ difficult. See [Reverse](../TP01/replay/magnitude/Reverse.lean).

A delivery of T including proofs for each comparison, exact failure points or bounds on the ratio itself requires a fresh check. The entire pointwise count function would allow recovery of membership and is beyond the supplementary table supplied free here. The [next section, T17](17-recovery.md), determines how much the original table does recover.
