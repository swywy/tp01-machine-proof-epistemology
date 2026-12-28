---
id: TP01-T35
type: theorem-with-proof
subject: "How much of the work of verification can the selection of a true statement perform?"
depends_on: [TP01-T9, TP01-T11, TP01-C741-FIVE]
keywords: [technological mediation, testimony, selective disclosure, context, machine teaching, matching, source withdrawal]
status: "Lean checks the general thresholds and conflict argument for five records. The custodian and anonymisation of dossiers form a thought experiment."
---

# How much of the work of verification can the selection of a true statement perform?

## 1 A protocol readers can try

Write each of [the five examples of Problem 741](../cases/741-five.md) on a card, shuffle and number the cards from 0 to 4 in order. The custodian knows the permutation. Readers know that exactly two cards bear sets that **cannot** refute the natural-density version, while three can. Ask only whether each card in turn gives a refutation. Record five N values. Swapping two cards serving the same use leaves the answer unchanged, so there are $\binom52=10$ possible tables.

The custodian discloses one index with that card’s **true** N value. Both parties agree in advance to arrange the five indices on an oriented circle and work modulo 5.

| Locations of both zeros | Custodian discloses | How the reader recovers the table |
|---|---|---|
| Adjacent i and i+1 | Position i has value 0 | Mark this and the next position 0 |
| Separated i−1 and i+1 | Position i has value 1 | Mark the two neighbours of this position 0 |

Each pair falls in exactly one row with a unique i. If readers trust the protocol and know the custodian follows it, ten messages decode ten tables. Suppose there is good reason to doubt compliance with the selection convention while the disclosed entry itself is still known to be true. Seeing a 0 leaves 4 positions for the second 0. Seeing a 1 permits any two of the four other positions, giving 6 possibilities. This is a **single-entry** protocol. The index itself carries information. It would be inaccurate to call the transmission one bit.

This qualifies the original question. Keeping a whole table often suffices, but considerable evidential weight can sometimes rest on **the rule by which a person or algorithm chose this item**. A claim that one row suffices should explain whether the warrant rests on the row alone or the reason for its appearance here. If the original input already identifies the rule and includes a reliable record of execution, count both as evidence. Withdrawing trust without deleting any field can make five of six candidates require exclusion afresh.

## 2 Mixing in equally correct new material

Another editor also knows all five values. There is no impersonation. During a database merge the editor simply displays several verified entries of the same kind together, erasing the mark that identified the first custodian’s choice. Could a cleverer single-entry protocol avoid misidentification after every such merge?

> **T35a.** No. With two entries one may reveal both zeros. With the original mark retained, the single-entry protocol of §1 remains available too.

**Proof.** A successful single-entry protocol must be bijective since there are ten records and exactly ten possible messages. Describe a table by the positions of its two zeros. Call the table assigned to $(i,0)$ by the name $A_i$. It has two positions including i. Call the table assigned to $(j,1)$ by the name $B_j$. It too has two positions and omits j.

If $i\in B_j$ and $j\notin A_i$, both tables permit the same merged true statements $\{(i,0),(j,1)\}$ with different original selections. The tables must be distinct since otherwise one table would have two initial messages. A decoder lacking the original selection mark cannot be right both times.

Thus success requires that whenever $i\in B_j$, both $j\in A_i$ and $i\ne j$ hold. The left side supplies ten ordered pairs and the right only five, a contradiction. This applies to any single-entry rule. Even if some tables may send an empty message, a rule successful under arbitrary additions could be extended by choosing any true entry for each such table, reducing to the case just refuted.

**Precedent.** [Kirkpatrick, Simon and Zilles 2019](https://proceedings.mlr.press/v98/kirkpatrick19a.html), Definitions 2, 6 and 7 and Theorem 8, already distinguish classical teaching sets, success under arbitrary consistent additions and non-clashing teaching. We use their clash criterion and give a counting obstruction for five actual uses. No one lies here. The paper’s technical term “collusion” implies no moral accusation against archivists. Requiring each record alone to exclude all other interpretations is generally stronger than non-clashing. In this example the two costs coincide.


## 3 Exact bounds for trust in selection combined with robustness to its later withdrawal

Generalise to n indexed positions assigned to named categories. The multiplicity $s_j$ of category j is known and $\sum_j s_j=n$. A world x is a complete arrangement of these categories, distinguishing only the uses currently requested. There are $P=n!/\prod_j s_j!$ worlds. A message m is an unordered set of **exactly** b distinct positions with their true categories. There is no additional signal from ordering, spacing, timestamps or the like. Assume $0\le b\le n$ and write $x\sim m$ for consistency.

Let $d(m)$ count the worlds still possible on the entries alone. If the message reveals $a_j$ items of category j, then
$$
d(a)=\frac{(n-b)!}{\prod_j (s_j-a_j)!},\qquad
T(a)=\binom nb\frac{b!}{\prod_j a_j!}.
$$
The first formula fills unrevealed positions with the remaining categories. The second first chooses positions, then fills them with the observed categories. Here $0\le a_j\le s_j$ and $\sum_j a_j=b$. Write $M_k$ for messages with $d(m)\le k$, so $|M_k|$ is the sum of $T(a)$ over a meeting that restriction.

Impose two requirements. Initially the custodian selects a message from x by a mutually known and trusted deterministic rule $f$. Readers must narrow x to **at most r possibilities**. This limits each message’s preimage. Suppose later the selection method comes under challenge but the entries themselves pass an independent recheck. Readers must still narrow the candidates to **at most k possibilities**. Now only $\sim$ is available and $f$ can no longer be relied on. The restriction is $d(f(x))\le k$. If the entries themselves are also questioned, return to the withdrawal policy of [T1](01-warrant.md). This model no longer directly applies.

> **T35b.** Such a protocol exists if and only if
> $$P\ \le\ r\cdot |M_k|.$$

**Necessity.** Each admissible message has a trusted preimage of size at most r. **Sufficiency.** Make r distinct slots for each admissible message. It suffices to map each world to a different compatible slot. Split one unit of weight from each slot equally among all compatible worlds. Every slot has at least one possible world. A permutation of positions takes any world to any other, simultaneously permuting slots and preserving compatibility and the allocated weights. Thus all worlds receive the same amount, $r|M_k|/P$, at least 1 by assumption. Any t worlds together receive at least t units and can receive them only from slots compatible with some world in the group. A slot has only one unit, so these worlds have at least t neighbours. Hall’s marriage theorem supplies a matching saturating the worlds. Dropping slot indices leaves preimages of size at most r per message.

Counting alone usually gives only necessity. Sufficiency here follows from **transitive symmetry on the world side**. Equal compatibility counts for all messages are unnecessary. For instance, among three worlds let two admit only m and the third n or p. Three messages are then available but unique communication fails. With fixed historical identities or positional restrictions on candidate worlds, check the matching condition directly. Full permutation symmetry cannot be presumed.

**Earlier work.** [Simon and Telle 2024, JMLR, §§4–5](https://www.jmlr.org/papers/volume25/23-1086/23-1086.pdf) relate teaching maps to saturating matchings and study maximum a posteriori and maximum likelihood teaching for particular observation models. Here there is no probabilistic learner. The custodian may select by prior agreement and the additional k restriction specifically controls performance after withdrawing that trust. The T35b proof applies the classical marriage theorem with this symmetry. It supplies no claim to discovery of the matching method.

## 4 What happens without a prearranged cue?

Consider a different arrangement. Random selection is allowed but irrelevant factors such as personal names and indices should not affect **which messages are possible**. If m can be sent from x, for every permutation p of positions it should be possible to send $pm$ from $px$. Readers know this arrangement, cannot observe the internal random seed and have no additional agreed ordering. Success is required for all possible outputs.

> **T35c.** Under this arrangement, keeping at most r candidates per message requires and suffices that every world have a true message satisfying $d(m)\le r$. The minimum number of entries to disclose for unique identification is $n-\max_j s_j$.

**Proof.** If x and y both agree with m they coincide on disclosed positions and have the same remaining category counts elsewhere. Permuting those other positions alone takes x to y and fixes m. Thus once m is possible, it is possible for all worlds agreeing with it. Conversely, permitting every message meeting the bound gives an admissible arrangement. Unique identification requires at most one category among unrevealed positions, since swapping two different categories creates ambiguity. Leave a largest category undisclosed to attain the bound. A numbered circle, a shared seed or an original selection identifiable to readers can each break this condition.

“Selection itself carries further information”, “the entries alone determine the answer” and “the answer survives additions of consistent material” are distinct claims. Section 1 relies on the first. Section 2 presents an obstruction to the third. Section 3 relaxes the second to at most k possibilities after withdrawal. Section 4 explains why some arrangements leave unagreed selection with no extra informational content. **It does not follow that adding true evidence causes a loss of knowledge.** Merging also erased the identity of the original selection. If the original message and its reliable provenance mark are retained, the original answering rule remains available after additions.

## 5 Returning the calculation to the five mathematical objects

Assign a row of uses to each index. Readers choose which columns matter. Disclosing one entry means providing all requested columns at one index. It is a unit distinct from a bit. Fix the question before comparing costs.

| Requested uses | Category multiplicities | Distinct full tables | Fewest entries for unique communication by trusted rule | Least worst-case candidates after withdrawal at that size | Entries needed for sufficiency on their own |
|---|---|---:|---:|---:|---:|
| N or G alone | 3,2 | 10 | 1 | 6 | 2 |
| L | 4,1 | 5 | 1 | 1 | 1 |
| NL or LG | 2,2,1 | 30 | 2 | 3 | 3 |
| NG | 2,1,1,1 | 60 | 2 | 3 | 3 |
| NLG | 1,1,1,1,1 | 120 | 2 | 6 | 4 |

Take NG. Two entries allow 10 position pairs. Filling both with the category occurring twice leaves three distinct categories, so d is 6. The same holds with one such entry and one singleton. With two different singleton categories the remaining entries consist of two alike and one different, so d is 3. Exactly $10\times3\times2=60$ messages of this last kind exist, as many as the worlds. T35b yields a protocol of unique transmission leaving at worst three possibilities after withdrawal. With NLG, however, two disclosed entries always leave three distinct categories, so d must be 6.

**Verification routes**

- The declaration `code_iff` in [Selection](../TP01/replay/disclosure/Selection.lean) gives the general equal-weight allocation and matching derivation. In [Delegation](../TP01/replay/disclosure/Delegation.lean), `plan_iff` handles both limits. [Profiles35](../TP01/replay/disclosure/Profiles35.lean) and [Licence](../TP01/replay/disclosure/Licence.lean) prove `threshold` and `neutral` for arbitrary finite categories of given counts and arbitrary finite positions. Expansion of multinomial coefficients and minimum-entry corollaries are derived separately in the text.
- In [One35](../TP01/replay/disclosure/One35.lean), `possible`, `clash` and `unstable` verify the specific protocol of §1 and the unconditional obstruction of §2. [Disclosure741](../TP01/replay/Disclosure741.lean) derives `named`, `realize`, `onlyRows` and `checkable` from five named theorems. Every two-zero table is realised by permuting the five actual examples and every such permutation gives such a table. No anonymisation by an actual problem library is claimed.
- The [independent Python implementation](../TP01/verification/disclosure.py) traverses the 18 integer partitions for 1–5 positions, all b and effectively different k, checking matchability directly by augmenting paths on either side of each transition. It separately computes results for the seven column requests on the five examples. Dynamic programming counts **4,992** feasible bijective assignments of the ten messages. A separate non-clashing backtrack finds **0**. Counts are no measure of empirical prevalence. Rerun `python3 -B verification/disclosure.py` to compare the [numerical record](../TP01/verification/disclosure-results.json).
- The [general proof record](../TP01/evidence/disclosure.json) and [application record](../TP01/evidence/disclosure741.json) are listed separately. Mathematical roles come from the [five-row table](../cases/741-five.md). The former needs no number-theoretic assumptions. The latter reintroduces the five objects in the actual APN declaration environment.

