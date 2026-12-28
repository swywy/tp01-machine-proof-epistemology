---
id: TP01-T37
type: theorem-with-proof
subject: "After separately compressing their lists, can two parties simultaneously select the same object for reuse?"
status: "Lean checks the sum theorem, the balanced protocol and two stronger lower bounds for five objects. Exhaustive decoding checks finite unbalanced schemes separately."
depends_on: [TP01-T36, TP01-C741-FIVE]
keywords: [collaborative proof, simultaneous communication, rechecking, witness selection, interpretability, scope of authorisation]
---

# How short can the lists be if both parties must refer to the same object next?

## 1 Whose work are we trying to save, and which part of it?

If both parties are already free to **pick** a common X, no messages are needed. If they can cite only items on their own lists, matters may differ. Suppose k≥1 distinct candidates have been checked in advance. Each party holds a nonempty list of eligible items. They must select one from the intersection as the object of subsequent joint discussion. All intersecting list pairs are in scope. Each party simultaneously sends a symbol once. On receiving the other’s symbol and using their own original, complete list, each must produce a name **acceptable to both and identical across the two outputs**. Prior agreement is permitted. No editor sees both lists, and no follow-up questions are allowed. The answer must be correct in every situation meeting the stated conditions.

In the five-row table for Problem 741 only B⁺ and X guarantee N and G together. Either suffices. For N alone one may choose S, B⁺ or X. To pass an example of A+A=ℕ to two people who will jointly fill in details, any of the five will do. If we require both colour self-sumsets to have positive lower density while retaining such an ambient set, all four except X qualify. Requiring N, L and G together leaves only X. We restrict attention throughout to the given five. There are of course more than five subsets of the natural numbers. This is a **thought experiment** about handing on existing proofs. No survey establishes which list any actual office holds.

Let p and q count the distinct symbols available. These numbers count distinguishable messages directly. With fixed-length binary encoding the two parties need $\lceil\log_2 p\rceil$ and $\lceil\log_2 q\rceil$ bits respectively. One bit length often accommodates several different alphabet sizes. We assume no probability distribution, so this gives no average compression length.

> **T37.** For every k each party needs at least $\binom{k}{\lfloor k/2\rfloor}$ symbols, and $p+q≥2^k$. With equal allowances on both sides, each needs exactly $2^{k-1}$ symbols, or k−1 bits each. For k=5 we must additionally have $p≤10\Rightarrow q≥27$ and $p≤11\Rightarrow q≥23$ and their transposes. For k from 1 to 5 these conditions together are also sufficient when interpreted as bounds on the available alphabets.

| k | Undominated feasible pairs for p≤q. Include their transposes as well |
|---:|---|
| 1 | (1,1) |
| 2 | (2,2) |
| 3 | (3,5), (4,4) |
| 4 | (6,10), (7,9), (8,8) |
| 5 | (10,27), (11,23), (12,20), (13,19), (14,18), (15,17), (16,16) |

The stronger bounds matter. If the parties must select one of five bases and Alice’s format distinguishes only 10 types of list, even 26 types for Bob fall one short. One additional symbol for Alice allows Bob to drop from 27 to 23. If a single editor has already been chosen to process both lists, transmitting a selection with at most five possible values suffices, but collecting the lists in advance carries a separate cost.

## 2 What form must lists with the same symbol take?

Write Alice’s and Bob’s encodings as $f(S),g(T)$. Group the nonempty lists by their codes.

1. **Lists within a class form a chain under inclusion.** Suppose Alice sends the same symbol for incomparable S and S′. Choose $a∈S\setminus S′, b∈S′\setminus S$ and give Bob {a,b}. Both situations are in scope and Bob receives the same message, yet must select a in the first case and b in the second. This is impossible. The same applies to Bob. Distinct lists of the same size therefore need distinct symbols. Taking the middle layer gives the individual lower bounds. For k=1 nonemptiness suffices.
2. **The two sides cannot simultaneously cross disjoint thresholds.** If $S⊊S′$ lie in one of Alice’s chains, $T⊊T′$ in one of Bob’s chains and $S∩T=∅$, the intersections $S′∩T$ and $S∩T′$ cannot both be nonempty. Otherwise all three cells $(S,T′),(S′,T′),(S′,T)$ are in scope. Bob cannot tell the first from the second, and Alice cannot tell the second from the third. All three must select the same object, which would have to belong to both S and T, a contradiction.
3. **This restriction also suffices.** Take any pair of chains. Discard lists participating in no valid cell for this pair. If any cells remain, the least remaining lists for Alice and Bob must intersect. Otherwise each intersects the greatest list of the opposite chain, violating condition 2. Pick any item in the intersection of the two least lists. It works for the whole block of valid cells. This gives an explicit decoder. It also explains an easily overlooked fact. Although each party may use the original list, the two symbols alone suffice to determine a usable option, since every valid cell connects by successive steps to the cell made up of the greatest lists.

Call the greatest list in a chain its terminal list. For any nonempty proper subset S, at least one of Alice’s S and Bob’s complement $S^c$ must be terminal. Otherwise a step upwards on each side triggers condition 2. Adding the full set, necessarily terminal on each side, gives $p+q≥2^k$. The formal proof assigns the empty set any existing symbol. Inputs with empty intersection never constrain outputs. Assign to each subset the symbol on a terminal side, recording which side it is. This defines an injection of the power set into the disjoint union of the two alphabets.

Conversely agree in advance on one object e. Each party reports every member of their list other than e. There are exactly $2^{k-1}$ messages. If the reports intersect, choose the first item of their intersection in a predetermined order. If they do not, the promise that the original lists intersect forces e to belong to both. This attains the sum bound and is optimal with equal allowances. There is no promise of success for arbitrary pairs of lists. If one must also report disjointness, lists differing by e alone must be distinguished.

## 3 Why can the sum bound be unattainable with five objects?

In the following count, a list on the right “can grow” if the right-hand side has a strictly larger list with the same symbol. This has nothing to do with granting additional editing rights.

**Step 1.** Alice’s ten triples require pairwise distinct symbols. If $p≤10$, every chain contains a triple, leaving no terminal list of size at most 2. If $p≤11$, there is at most one such terminal list E. If E exists, every one of the other ten chains contains a triple.

**Step 2.** Suppose a pair T on Bob’s side can grow. Take a new member j of its extension. Alice’s complementary set $T^c$ has three elements. It contains exactly two pairs including j. If either pair can grow, its extension must remain within $T^c$, or condition 2 of the preceding section would apply. The only possible extension is $T^c$. The two pairs lie in different chains, so they cannot both reach it. At least one must therefore be a terminal pair on Alice’s side.

**Step 3.** Of the 26 lists on the right of size at least 2, all must be terminal if Alice has no small terminal list. Growth of a pair on the right conflicts with Step 2. If any larger list could grow, Alice’s corresponding complement would have to be a small terminal list. If Alice has a unique small terminal list E, the right side has at most four possible exceptions, namely $E^c$ and, when E is a pair, the three pairs disjoint from it. The estimate remains valid when the empty set receives any existing symbol.

**Step 4.** If Alice’s full set shares a chain with some triple U, then Bob has at least one terminal singleton. Let $U^c=\{a,b\}$. If {a} can grow, its extension must miss U. Otherwise Alice’s extension of U to the full set would yield the conflict in condition 2. Thus {a} can grow only to {a,b}. The same applies to {b}. Two distinct singletons lie in different chains and cannot both reach this pair.

For $p≤10$ the chain containing Alice’s full set necessarily contains a triple. Hence $q≥26+1=27$. For $p≤11$ with E present, the full set is outside the chain ending in E and still shares a chain with a triple. Thus $q≥26-4+1=23$. Without E we already have $q≥26$. Interchange the two sides for the converse bounds. The improvements over 22 and 21 from the sum bound alone turn on the possibility of nesting the lists simultaneously.

## 4 Reproducible proofs and finite certificates

- In the [general proof](../TP01/replay/joint/Exchange.lean), `works` explicitly allows the complete local list as input. `nested`, `collision`, `complementary`, `injection` and `total` check the necessary conditions above. `omitted` and `symbols` check the scheme omitting one preselected object. For the middle-layer count and the general sufficiency argument in §2, item 3, we rely on the written proof above.
- In the [geometric restrictions](../TP01/replay/joint/Ends.lean), `pair_end` and `triple_singleton` correspond to Steps 2 and 4. In the [terminal-list count](../TP01/replay/joint/Five.lean), `inject_level`, `bound_ten` and `bound_eleven` give the three most demanding lower bounds for five objects. There are 33 items in the [axiom output](../TP01/evidence/joint.txt). The results apply to any five distinct names chosen in advance, without requiring additive properties of the objects. The mathematical application uses the previously checked [five property profiles](../cases/741-five.md).
- The [finite construction certificates](../TP01/verification/menu-certificates.json) are keyed by `k/p`. The two columns give the two parties’ classes in order, each class a chain. The low bit denotes the first object. The values 1, 2 and 4 denote the first three singleton lists, and 3 denotes the first two objects together. The program checks that each nonempty list occurs exactly once, then directly intersects all valid cells for each symbol pair, takes the low bit as the decoded answer and rechecks cell by cell. Each k has $4^k-3^k$ valid input pairs. Including transposes, 11,147 cells were checked, with repetitions across schemes. The [program](../TP01/verification/exchange.py) and [itemised output](../TP01/verification/exchange-results.json) require no optimiser.
- **Separate discovery from validation.** The search used SciPy’s HiGHS interface to select two compatible chain families. Each candidate strict-inclusion edge had a 0/1 variable. Each vertex could have at most one incoming and one outgoing edge. Simultaneous crossings of the kind in §2, item 2, were forbidden. The chain count is the number of nonempty lists minus the number of selected edges. Our initial conjecture was that the middle-layer and sum bounds might jointly suffice. No scheme emerged at 10 or 11 for five objects. The proofs above and new feasible lists followed. The lower bounds do not rely on an optimiser’s report of infeasibility. Rechecking requires no optimiser.

## 5 What does this explain?

This is an intersection search problem, a subject with a substantial literature. On p. 2 of the author’s manuscript, [Gavinsky 2020](https://cjtcs.cs.uchicago.edu/articles/2020/3/contents.html) requires the input spaces A and B to guarantee intersection across the entire product $A×B$ and studies, among other things, interactive randomised communication. Here the valid domain comprises **all intersecting pairs of lists** and generally fails to factor as the product of two independent input spaces. The parties send simultaneously and each outputs an answer, with zero error. The objective counts symbols. Neither set of bounds applies directly to the other setting. The three-cell argument in §2 instantiates the principle of common information and connected components. A limited search warrants no claim of priority in any discipline.

Return to the philosophical question. If a reader’s next step requires only some mathematical predicate to hold, more eligible objects usually help. If two parties must sign separately for **the same referent**, and the service must support every combination of lists arising from the additional objects, a wider scope for handover may require more distinctions to be preserved. On a fixed input domain, simply adding feasible options to each cell cannot invalidate an old protocol. An increase in cost requires an expanded input domain for the commission. Conflating the two would turn a conditional institutional cost into a purported general law that the more mathematical results we have, the harder human coordination becomes.
