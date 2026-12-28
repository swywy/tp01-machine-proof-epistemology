---
id: TP01-T4
type: theorem-with-proof
status: "Lean 4.27.0 checks the main biconditional and reduction to singleton conclusions"
subject: "Determining the minimum number of contrary premises for correction tests with indistinguishable sources and alternative conclusions"
depends_on: [TP01-T3]
keywords: [technological mediation, epistemic dependence, disjunction, fallibilism, checkability, explainability]
---

# An exact condition for rules with alternative conclusions

## 1 Why extend the model?

Suppose that after one testimony is withdrawn the remaining material guarantees only that at least one of two baseline answers holds. This admits 01, 10 and 11. Intersection can produce the excluded 00. Applying [T3](03-corrections.md) mechanically would overestimate the power of a review limited to confirming earlier answers. The following extension admits general alternatives.

## 2 Model

Retain $R,D,M_F,P,\mathcal C,b,t=b+1$ from T3. Keep the unique initial baseline and monotonicity in failure sets. Replace intersection closure by the following restriction. Fix a family $\mathcal L$ of nonempty subsets of readings containing all singletons. The feasible rows at each exact failure set must be describable by a conjunction of rules of the form

$$
\bigwedge_{i∈A} x_i\ \Longrightarrow\ \bigvee_{j∈L} x_j,\qquad L∈\mathcal L .
$$

Here $x_i$ indicates that the true answer to reading i agrees with its baseline, and $A$ may be empty. The restriction concerns the **relation on visible answers after eliminating auxiliary variables**. Consider $x∨h$ and $h⇒y∨z$. Each has at most two items on the right. Hiding $h$ leaves the visible relation $x∨y∨z$, which cannot be represented by such rules with at most two items on the right. Excluding the all-zero row requires at least one rule with an empty premise. If its conclusion omits an item, making only that item true violates the rule even though the three-way disjunction holds.

For finitely many readings, the following semantic condition is equivalent. For every $v∉M_F$ there is $L∈\mathcal L$ disjoint from $v$ such that all rows of $M_F$ containing $v$ intersect $L$. In one direction take any rule violated by $v$. Its premise must be contained in $v$. Conversely, for each excluded row use all its positive items as premises and take $L$ above as the conclusion. These rules eliminate all the target rows and no feasible ones. The Lean file takes the semantic condition as its definition.

## 3 Exact criterion

> **Theorem T4.** Restricted review responses suffice in this model class to determine all future responses to reversals if and only if the following condition holds. Choose an available policy $P$, a nonempty maximal failure set $H∈\max P$ and, for each $J∈\max P$, a label consisting of a set of alternatives $L_J∈\mathcal L$. There must always be an available policy $Q$, possibly $P$ itself, and a set $Z⊆R$ such that
> $$
> H∈Q⊆P,\qquad |Z|≤t,\qquad
> Q⊆\bigcup_{J∈\max P,\ L_J⊆Z}↓J .
> $$
> **All** members of a label must lie in $Z$. Hitting just one usually does not suffice. A policy whose maximal element is the empty set has only the failure-free state, already fully determined by the baseline.

The declaration covers_iff in [Disjunctions.lean](../TP01/verification/Disjunctions.lean) checks both directions. The declaration singleton_iff separately proves that when $\mathcal L$ contains only singletons, this structural restriction is exactly intersection closure as in T3. Policies and queries are defined in Tests.lean. Lists in Lean permitting duplicate entries do not change the minimum number of items. Removing duplicates can only shorten the list.

**Sufficiency.** If two dossiers have different full rows under $P$, take $v∈U_X(P)∖U_Y(P)$ and choose a maximal scenario $H$ supporting it. As the initial rows agree, $H≠∅$. For each $J∈\max P$ choose a conclusion $L_J$ violated by $v$ as in §2. Use coverage to obtain $Q,Z$ and remove from $Z$ items also in $v$. The selected covering labels remain intact. Confirm the positives in $v$ and reverse all items in $Z$. X passes at $H$. Every row of Y at $Q$ belongs to at least one covered $Y_J$. If it contains $v$ it must satisfy at least one item in $L_J$, so it cannot pass. A restricted test has distinguished the dossiers.

**Necessity.** Suppose some $P,H,(L_J)$ lacks coverage. Construct Y by requiring at every nonempty $F$ that $v∩L_J≠∅$ for every $J∈\max P$ containing $F$. At $F=∅$ additionally require the baseline. Construct X by admitting the all-zero row as an extra only at $H$. Every failure set strictly containing $H$ lies outside $P$ and allows all rows, preserving monotonicity. Only one maximal element constrains $H$. Replacing its unconditional disjunction by rules $x_i⇒⋁_{j∈L_H}x_j$ for all $i$ adds precisely the all-zero row. The T3 construction controlling the range of effectiveness by dependencies $D∖J$ and immediate proper subsets of $H$ still works.

Y does not admit the all-zero row under $P$. A restricted test distinguishing the dossiers must rely on the new all-zero row of X. Its confirmation set is empty and $H∈Q$. Policy $Q$ cannot contain a scenario outside $P$ because Y then admits the all-zero row. For any nonempty $F∈Q$, if there were no $J⊇F$ with $L_J⊆Z$, set every item outside $Z$ to 1. This row would hit every required $L_J$ and let Y pass too. Thus every nonempty $F$ must be covered. Since $H$ is nonempty, a maximal element covering it covers the empty set as well. This gives the missing coverage, a contradiction.

## 4 What changes the cost of a review?

Define $u(s)$ as the maximum union size obtainable by choosing $s$ permitted conclusion sets with repetition. With only the anonymous budget $P_k$ available, where $1≤k≤d$, covering any maximal element requires choosing $P_k$ itself, so all maximal elements must be covered. The minimum number of contrary premises is therefore $u(\binom dk)-1$. Take the maximum when all count levels are offered. With all named $↓H$ available one need handle only one label at a time. The minimum is $u(1)-1$ whenever there is at least one source. The lower bound holds because a maximal element $H$ can be covered only by itself. For the upper bound take $Q=↓H$.

If all nonempty disjunctions with at most $w$ items are permitted, $u(s)=\min(r,ws)$. The upper bound comes from union size. For the reverse bound fill the sets in order with distinct items, repeating only when they run out. Thus for $d≥1$ we have the following costs.

| Available policies | Minimum number $b$ of contrary premises |
|---|---:|
| All named sets | $\min(r,w)-1$ |
| Only anonymous $P_k$ with $k≥1$ | $\min(r,w\binom dk)-1$ |
| All anonymous count levels and no other policies | $\min(r,w\binom d{\lfloor d/2\rfloor})-1$ |
| No failures only | 0 |

These are combinatorial corollaries of T4 derived by hand. Subtract 1 because the final item queried does not count towards the contrary premises. For $d=0$ only the no-failure and empty policies remain, so the cost is always 0. If the permitted disjunctions have structure, $u(s)$ accounts for their overlap and is more precise than always using $ws$.

Consider three readings and two sources. If each rule concludes a single item, named reviews require no contrary premises and anonymous budgets require one. Allowing any two-way disjunction yields one and two respectively. Allowing a three-way disjunction requires two contrary premises even with separate queries for every source. The question concerns the responses a record must be able to give. No actual counterexample or historical reversal of two conclusions is required.

## 5 Independent check

[alternatives.py](../TP01/verification/alternatives.py) generates truth tables directly for each actual rule and intersects them repeatedly to enumerate all representable row families. For two named sources and three readings it then enumerates all monotone dossiers and checks for each available menu whether grouping by restricted responses recovers the full responses. This procedure is independent of judgement by label coverage. Three singleton conclusions are required. The optional alternatives are three binary disjunctions and one ternary disjunction, giving 16 dictionaries. Each is tested on 31 nonempty menus with two nontrivial reversal bounds, giving 992 classification decisions in complete agreement. See [raw output](../TP01/verification/alternatives-results.json).

| Permitted rule conclusions | Single-scenario row families | Complete dossiers | 31 menus by minimum b = 0 / 1 / 2 |
|---|---:|---:|---:|
| Singletons only | 61 | 16,425 | 19 / 12 / 0 |
| Add one specified two-way disjunction | 79 | 28,558 | 1 / 18 / 12 |
| Add all two-way disjunctions | 120 | 66,250 | 1 / 18 / 12 |
| Any nonempty disjunction | 128 | 78,125 | 1 / 0 / 30 |

Classical Horn theory and preservation of queryable information provide the technical starting point. T4 fixes both **which source scenarios can be distinguished** and **which corrective premises may be imposed**, characterising their joint sufficiency for the entire restricted class of rules. No claim is made that an equivalent formulation is absent from the logic or database literature. The contestable claim is that an institution promising this power of correction may not discard the informational distinctions required by the criterion.
