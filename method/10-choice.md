---
id: TP01-T10
type: argument-and-theorem
subject: "When just one useful conclusion is required there may be no coarsest sufficient summary"
status: "The general criteria have Lean checks. Counts use exhaustive Python enumeration. Evidence conditions follow the case table."
depends_on: [TP01-T9, TP01-C741-FIVE]
keywords: [choice, information partition, epistemic responsibility, feedback, evidence revision, hypergraph, coarsest record]
---

# Just tell me one conclusion I can use

## 1 Having an answer and knowing every item’s answer

[T2–T8](02-records.md) specify a determinate correct response to each question. If one gives the whole response table, equality of tables is the coarsest sufficient classification. Change one commitment. Readers ask for just one verified conclusion about the fixed object that they can still use. When several are correct, the editor may choose any. If none is available, this must be reported accurately. One cannot always defer to avoid error.

Readers may already know some conclusions or be unable to use them in their next step. The editor saves a summary before learning which uses readers have excluded. The full object record is available when saving but only the summary and exclusion list when responding. This is a thought experiment about finite dossiers. If complete answers can still be recomputed from object names at any time, count that ability as available information too. There is no assumption that actual original materials must be destroyed.

Let x be a scenario and $S_x⊆K$ its usable options. The family $\mathcal D$ of permitted exclusion lists is downward closed. Choose one item from $S_x\setminus D$, replying “none” exactly when the difference is empty. This operation differs from withdrawing an evidential assurance in [T1](01-warrant.md). The same D directly excludes the same uses across scenarios, leaving mathematical truth unchanged. If withdrawing a shared lemma affects different options in different scenarios, first update the evidence and then test as in [T9](09-use.md).

Scenarios with the same summary form a block C. **Sufficiency** means that for any given D one correct response always works throughout the block. **Coarsest** means coarser than or equal to every sufficient partition, equivalently computable from any sufficient summary alone. **Fewest groups** counts only the number of distinct summaries. These last two requirements are different.

## 2 Necessary and sufficient condition for merging

> **T10a.** A group C of scenarios can share a summary if and only if at least one of the following conditions holds.
>
> 1. All $S_x$ in the block are identical.
> 2. The options common to all scenarios in the block, $J_C=\bigcap_{x∈C}S_x$, do not constitute a permitted exclusion list.

**Proof.** The first condition permits fresh selection from the same list and, where necessary, a common response of none. Under the second condition, downward closure ensures that every permitted exclusion list leaves at least one common option. Conversely, suppose all of $J_C$ can be excluded and two lists differ. After excluding $J_C$ no common option remains. At least one list still has an element, so a common response of none is impossible. See criterion in [Menus.lean](../TP01/verification/Menus.lean).

When at most t items may be excluded, the second condition is $|J_C|>t$. Records with identical options both give none once emptied. Omitting the first condition would wrongly separate identical records.

> **T10b.** Form a graph joining two scenarios whenever they can share a summary. A coarsest sufficient partition exists if and only if each vertex together with all its neighbours can share a summary. In that case this closed neighbourhood is precisely the block of the vertex.

**Necessity.** Merging only a compatible pair and leaving the other vertices separate gives a sufficient partition. Any coarsest partition must group this pair. Conversely, every pair within a block must be compatible. Thus a vertex and its neighbours must be compatible as a whole.

**Sufficiency.** If every vertex can be merged with all its neighbours, two vertices sharing a neighbour can be merged as well. Compatibility is reflexive, symmetric and transitive, giving equivalence classes. Each class is just the group above and so really is sufficient. Every sufficient partition refines these classes. See together, canonical and coarsest_iff. This criterion does not even require a downward-closed exclusion family. Downward closure is used to reduce compatibility of an entire group to the two conditions in T10a.

The criterion requires joint compatibility. Even transitive pairwise compatibility allows three lists $\{a,b\},\{b,c\},\{a,c\}$. For t equal to 0 each pair is compatible yet no option is common to all. Finding connected components or cliques alone cannot complete the check.

## 3 A divergence for actual mathematical objects

Fix a complete additive basis $A+A=\mathbb N$. Readers may cite any one of four judgements in subsequent work. Each concerns **this fixed A in hand**. N, L and G indicate obstructions and U the existence of a suitable partition. Each direction is specified below to avoid confusing the existential second question with the universal first one.

- **U** A has a bipartition in which both colour self-sumsets have positive upper density.
- **N** No bipartition of A makes both colour self-sumsets have natural densities that exist and are positive.
- **L** No bipartition of A makes both colour self-sumsets have positive lower density.
- **G** No bipartition of A makes both colour self-sumsets have bounded gaps.

The rows below come from the [mathematical classification and source review](../cases/741-five.md). All complete bases support U by the general theorem for the upper-density version of 741(i). The other three items admit exactly five combinations, each with a concrete object. These are mathematical scenarios. No readers’ opinions were simulated.

| Record | Reportable uses | Short locator |
|---|---|---|
| Whole set | U | Colouring modulo 8 |
| S | U, N | APN’s SandorA, colouring modulo 4 |
| Z | U, G | Construction at scale $100^k$ |
| B⁺ | U, N, G | Finite supplementation of the construction by Alexeev et al. |
| X | U, N, L, G | Simultaneous witness given here |

**Readers cannot exclude any use.** One response works for all rows. Giving U alone fulfils the commitment. This implies neither identity of the five objects nor equal theoretical value.

**Readers may exclude one item.** The whole set must stand alone. If U is excluded it can only yield none. S and B⁺ can be grouped since they share U and N. Likewise B⁺ and Z can be grouped. Yet S and Z cannot. Removing U leaves N and G respectively, each true of its own object and false of the other. Hence no coarsest sufficient partition exists. At least three blocks are necessary and three suffice.

**Four ways of minimising groups.** Leave the whole set alone, with S and Z on separate sides. B⁺ and X each have two possible destinations. Every scheme allows a usable conclusion after excluding U. One can group X with S in one scheme and with Z in another. An additional question, “Does every member of this block support N?”, receives different information from the two partitions. Both discharge the original task of giving any one use.

**Readers may exclude two items.** Only B⁺ and X can be grouped, so a coarsest classification exists again. With three exclusions even those two must be separated.

| Exclude up to t items | Sufficient partitions | Minimum groups | Minimising schemes | Coarsest sufficient partition |
|---:|---:|---:|---:|---|
| 0 | 52 | 1 | 1 | Merge all |
| 1 | 10 | 3 | 4 | None |
| 2 | 2 | 4 | 1 | Merge only B⁺ and X |
| 3 | 1 | 5 | 1 | Distinguish all |
| 4 | 1 | 5 | 1 | Distinguish all |

The counts are of equivalence relations on five distinct lists, ignoring renamings. If only the three kinds of obstruction are reportable, remove U. The minimum numbers of groups for t from 0 to 3 are then 3, 4, 5 and 5. Reporting just one use requires no fixed priority for U. Conversely, a stipulation to try N before G makes the response a specified function and classification by equality of values applies again.

## 4 Why the phenomenon extends beyond this size

**Even a unique shortest summary need not be coarsest.** Consider a synthetic example separate from the mathematical case. Four records respectively support $\{b\},\{a,b\},\{a,c\},\{c\}$. No exclusion is allowed. The unique two-block scheme groups the first two and the last two. Another sufficient scheme groups the middle two and leaves the endpoints separate. These three blocks do not recover the two above. Forcing all mergeable records together would even place both endpoints in one block without a common option. A unique scheme chosen by minimum file size still loses distinctions preserved by another adequate explanation. Size here measures only the number of labels.

**Which exclusion limits may lack a coarsest partition?** Any prescribed finite $E⊆\mathbb N$ can be exactly the set of exceptional limits. For each $j∈E$ take a set $C_j$ of j common labels and two fresh labels $a_j,b_j$. Form three records
$$
C_j∪\{a_j\},\quad C_j∪\{a_j,b_j\},\quad C_j∪\{b_j\}.
$$
Use completely disjoint labels across groups. At $t<j$ merge the whole group. At $t=j$ the middle record can be merged with either end but the ends cannot be merged, so no coarsest partition exists. At $t>j$ all three stand alone. Different groups are never compatible, so T10b proves the result. For empty E use one record. Thus as readers’ permissions grow, the **minimum number of groups** is nondecreasing while **existence of a coarsest account recoverable from every sufficient account** can change repeatedly. Three rows suffice to produce one change.

## 5 Checks and objections

The [enumeration script](../TP01/verification/menus.py) checks records, exclusions and responses individually and separately predicts the result using T10a. It filters all partitions for adequacy, directly checks for one merging every pair merged by any adequate partition and compares with T10b. For 1, 2 and 3 options it enumerates all nonempty tables of distinct lists together with all downward-closed policies including the empty policy. The respective counts of table–policy combinations are 9, 90 and 5,100, with 12, 306 and 422,920 candidate partitions checked. Among the 5,100 combinations for three options, 806 lack a coarsest partition and 800 have multiple schemes with the fewest groups. The six remaining cases exemplify the preceding section’s phenomenon. Further checks cover the 52 partitions of the five actual roles and all 63 nonempty exceptional sets from the six limits 0 to 5. See [raw results](../TP01/verification/menus-results.json). These counts serve verification only. They give no frequencies in real applications.

**“Any true statement will do” is too weak.** I agree that this commission is very weak. It captures tasks such as finding one usable lemma, picking a proved property or choosing one citable reason. If a reader asks about a specified property, another statement that happens to be true cannot discharge the request. The result depends on precisely this difference.

**“Just keep all the records.”** That always meets the informational requirement. The question is whether a reduction has a minimum requirement common to every equally adequate approach. Without a coarsest classification editors can still choose a reasonable short form but need to explain the uses it preserves. Full dossiers, public display and access policy can be designed separately.

**“This just redescribes uniform strategies or set cover.”** [Fervari et al.](https://doi.org/10.24963/ijcai.2017/143) analyse knowing how to act through executable strategies in indistinguishable states. [Hypergraph methods](https://arxiv.org/abs/2204.02586) in information compression also use groups of compatible inputs for tasks allowing several reconstructions. T9 claims no independent invention of one-step uniform choice or covering numbers. More directly, T10b substantially reformulates the partition-question criterion in [Ciardelli 2017](https://doi.org/10.12775/LLP.2017.017), Theorem 1 and example (13), for deterministic summaries. The [correspondence between the formulations](../argument/dispute.md#7-what-counts-as-a-complete-answer) also explains how proposing a single use can be a complete answer. What is proposed here is a specific evidential handover task, **give one remaining use after certain exclusions or report none truthfully**, with the T10a condition, a separation of coarsest from fewest and a family of examples actually realisable in mathematical catalogues. This does not warrant a claim that the related combinatorial theorems have no precedent.

**What would defeat the application?** If any of the five objects lacks a listed property, the five-row table must be recalculated. If at response time the editor can inspect the concrete construction and rerun checks uncounted in the summary, informational insufficiency must be reassessed. If the system must report every applicable property individually, the statement that no coarsest summary exists is false for that system. Precisely because the tasks differ, I do not claim that all mathematical explanations lack a common standard.
