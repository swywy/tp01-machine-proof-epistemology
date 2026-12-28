---
id: TP01-T12
type: theorem-with-proof
subject: "Which column suffices when any one of several questions may be answered?"
status: "Lean 4.27.0 checks three criteria for finite tables. A separate program checks the counts."
depends_on: [TP01-T9, TP01-T10, TP01-C741-FIVE]
keywords: [question dependence, choice of answer, median algebra, majority operation, sufficient partition, preservation of evidence]
---

# When no is an admissible answer, can one column replace several?

## 1 An objection to the earlier conclusion

[T10](10-choice.md) lets editors give one usable true assertion. This raises a question of polarity. Knowing that a set can serve as a counterexample is useful, but knowing that it cannot may prevent a misquotation. If both yes and no are allowed, could the absence of a coarsest sufficient summary be merely an artefact of the earlier restriction on polarity?

Change the commitment. The editor knows which record is in hand and saves a summary. The recipient later supplies a set Q of acceptable questions. The editor must identify one question i in Q and give its correct answer, affirmative or negative. The recipient may specify the range of permitted questions but cannot respond to the answer by insisting on a different question after all. A commitment to individual follow-ups must include individual questions as possible requests. If none remain, both sides know that none is the only response, so empty requests can be omitted.

Let $I$ be a finite question set, $W$ a nonempty record set and $a_i(x)∈\{0,1\}$ the ith answer for record x. Let $P$ be the family of permitted nonempty Q. A summary partitions W into blocks. One can answer Q on a block C precisely when Q contains an i for which $a_i$ is constant on C. Crucially one chooses i after seeing the summary and Q, so different blocks may choose different questions.

**A restriction.** Some results below deal only with direct retention of exact answers in specified columns. Retaining $J⊆I$ merges records that agree itemwise on J. Others allow any deterministic summary. The difference is substantive in the [scale counterexample](13-scales.md).

## 2 Can several columns jointly determine a new fact?

A table is **closed under majority** if the coordinatewise majority of any three feasible records is again the answer vector of a feasible record. Repeated rows are allowed. Majority here is an algebraic test on a relation. It involves no vote and grants no extra credibility to majority opinion. Binary tables constrained solely by literals and binary clauses have this property. For example, if $L⇒N$ holds on three rows and L holds on two, N holds on at least two. For the converse characterisation see [Schwerdtfeger v6, Lemma 6](https://arxiv.org/abs/1312.4524v6).

> **T12a Local condition.** A table is closed under majority if and only if for each actual row x, set J of retained columns and question i, whenever the J-block containing x determines i, either i is constant or one column of J alone determines i at x.

The qualification “at x” allows a column to be useful when its value is 0 and useless when it is 1. Replacing determination by correlation, high likelihood or a few exceptions puts the claim outside the theorem.

**Proof.** Under majority closure every set fixing a column value has the following convexity property. If at least two of three points lie in it, so does their coordinatewise majority. Finitely many such sets intersect jointly whenever they intersect pairwise. For three sets take a point in each pairwise intersection and then the majority of these three points. For the general induction intersect the last set with each preceding set. The resulting family remains pairwise intersecting. This is the finite Helly property of median algebras. See [Bowditch 2024, Lemma 7.1.1](https://warwick.ac.uk/fac/sci/maths/people/staff/brian_bowditch/median-algebras.pdf).

Suppose i is nonconstant and no individual column determines it. For each retained column one can separately find a point agreeing there with x and taking the other value of i. Apply the preceding argument to all these column equalities together with “i takes the other value”. The column equalities intersect pairwise at x and each intersects the set giving the other value. Hence some point agrees with x throughout J yet differs at i. This proves the claim by contraposition.

Conversely, suppose the local condition holds. A target vector b jointly realisable by some record on any pair of columns, including the same column twice, can be realised column by column. Suppose the values on J are realised and i is being added. If addition is impossible, the current J values force i to be opposite to b. By the local condition this is constant or forced by some single column j. Either possibility contradicts realisability of b on i or on j and i. Take b to be the coordinatewise majority of any three rows. Any two subsets of at least two of the three rows intersect, so majority values in any pair of columns are simultaneously attainable. This proves closure. The formal check also establishes equivalence with completeness of binary projections.

## 3 Can one column serve every scenario?

> **T12b Whole-table condition.** Assume majority closure. Fix a request Q. Retaining J suffices at every record to answer one question in Q if and only if Q contains a constant or there is a **fixed** $j∈J$ such that retaining this column alone suffices for Q.

This is stronger than applying T12a to each row. The latter only identifies a useful column at a particular x. Here j is chosen once for all x. After observing $a_j$ one may still select different i for 0 and 1. When several requests use one summary, different Q may rely on different j.

**Proof.** Set aside the case where Q contains a constant. Call a value of j “ineffective” if by itself it determines no item of Q. Suppose every column of J has an ineffective value. Ineffective values of two columns can always occur together. Take a row x with j ineffective. If k is already ineffective at x we are done. Otherwise that value of k determines some item in Q. One must be able to change k while keeping j fixed, or j too would determine that item. Since k is binary its other value must be ineffective. We obtain a row with both j and k ineffective.

The condition “column j takes an ineffective value” depends on one column only, so has the convexity property of the preceding section. Finite Helly gives a row with every item in J ineffective. By T12a its J-block cannot determine any item of Q. For the converse use the constant or the indicated column directly. When J is empty simply check for a constant.

**The reverse implication fails.** Keep all three-bit binary records except 111. The majority row of 110, 101 and 011 is missing. At 110 the first two items together force the third to 0, while neither alone can do so. Yet on the whole table if $J∩Q=∅$, the J-block of the all-zero row still contains the row obtained by setting any single position in Q to 1, so J fails. If there is an intersection, any column in it suffices. This table satisfies the whole-table equivalence for every J and Q.

**A boundary in the other direction.** Take the three-bit even-parity table 000, 011, 101, 110. Knowing the first two columns always determines the third, but neither column alone suffices. This example has neither majority closure nor the whole-table single-column property.

## 4 Which distinctions must survive in an arbitrary record?

Two questions carry the same information when they induce the same bipartition on all records. This includes a column and its negation. Write $J_P$ for columns that may in effect be requested individually. For each such column some authorised Q consists entirely of questions carrying the same information as that column. Every sufficient summary recovers all answers in $J_P$. Two rows disagreeing on one of these columns cannot jointly answer the corresponding request.

> **T12c Coarsest summary.** Assume majority closure. A coarsest sufficient summary exists if and only if for every $Q∈P$, Q contains a constant or some column of $J_P$ alone suffices for Q. When it exists, the coarsest summary records exactly the answers to $J_P$ up to relabelling.

**Proof.** Under the stated condition saving these mandatory columns suffices, and every sufficient summary must preserve their distinctions. For necessity we must also exclude the possibility that a coarsest summary includes further distinctions. Let x and y agree on all mandatory columns. If merging just x and y suffices, every coarsest sufficient summary must merge them. Otherwise there is an authorised Q containing only columns on which they differ. The columns of Q cannot all carry the same information, since then x and y would already differ on mandatory columns.

Hence there is a z agreeing with x on one of their differing columns and with y on another. Otherwise all records on these columns would show exactly the entire pattern of x or of y, making the columns informationally identical. Let w be the record giving the coordinatewise majority of x, y and z. Where x and y agree it retains their value. Elsewhere it takes z’s value. Thus both pairs x, w and w, y differ on strictly fewer columns and still agree on mandatory columns. Induction and transitivity of equivalence force every coarsest summary to merge x and y. It can therefore be only the partition by equality on mandatory columns. Apply T12b to finish.

**The premise matters.** Take the three rows 100, 010 and 001 with just two requests. One asks for either the first or the second item and the other demands the third. The third is the only mandatory column and alone cannot handle the first request. Yet no two rows can be merged, so the full three-row distinction is coarsest. Their majority 000 is missing. The example also shows how a different question-answering task may force distinctions between two facts neither of which is individually recoverable from the mandatory column.

## 5 Back to Problem 741

In the order U, N, G, L the five rows are 1000, 1100, 1010, 1110 and 1111. U means existence of a good partition for positive upper density. The remaining columns mark obstructions for positive natural density, bounded gaps and positive lower density respectively. See [proofs by item](../cases/741-five.md). With U fixed, the possibilities are exactly those constrained by $L⇒N$ and $L⇒G$, so the table is majority-closed. Negating any column leaves the results below unchanged.

| Maximum questions excluded | Sufficient partitions | Fewest blocks | Minimising schemes | Coarsest sufficient partition |
|---:|---:|---:|---:|---|
| 0 | 52 | 1 | 1 | Merge all |
| 1 | 34 | 2 | 6 | None |
| 2 | 10 | 3 | 4 | None |
| 3 | 1 | 5 | 1 | Distinguish all |
| 4 | 1 | 5 | 1 | Distinguish all |

With one exclusion the worst case is exclusion of U. Knowing whether N holds in advance permits an answer on N. If N is excluded instead, answer U. Knowing only G in advance also works. No common coarsening of these two schemes is adequate. With two exclusions only two nonconstant questions such as N and L may remain. One three-block scheme groups the whole set with Z and S with B⁺, leaving X alone. Only G varies within each of the first two blocks, so a fixed answer can always be chosen from at least two remaining questions. With three exclusions single-question requests require the full table.

**Enumeration scope.** The [program](../TP01/verification/signed.py) traverses all nonempty tables without repeated rows on 1 to 4 columns, numbering 3, 15, 255 and 65,535. Respectively 3, 15, 165 and 4,169 satisfy the T12a condition. Counts satisfying the T12b equivalence but failing T12a are 0, 0, 56 and 43,956. For up to three columns all request rules and partitions were also checked independently. The four columns of Problem 741 give 15 nonempty sets of questions and $2^{15}=32,768$ possible request families including the empty family. Comparing all of them against the 52 partitions and T12c gives 9,984 request families with no coarsest sufficient partition. These combinatorial counts measure no incidence of requests in practice. See the [results file](../TP01/verification/signed-results.json).

## 6 Existing theory and this study

- [Ciardelli’s 2016 dissertation *Questions in Logic*](https://projects.illc.uva.nl/inquisitivesemantics/assets/files/theses/Ciardelli2016_QuestionsInLogic.pdf), §1.1, already treats dependence as entailment between questions. Section 4.7 focuses on the fragment requiring just one example. The task here for a given Q can likewise be expressed as the joint resolution of retained questions sufficing to resolve some one of a set of questions. This conception is not a new theory.
- Majority closure, binary constraints and the Helly property are established tools. T12a reformulates them as local determination. T12b also uses the fact that values from two sets of ineffective values can always be chosen to occur jointly. T12c then characterises when the columns forced by individual requests form a coarsest partition among arbitrary deterministic records. This study supplies the derivation and the specific application without claiming priority for the theorems.
- [Signed.lean](../TP01/verification/Signed.lean) checks the finite Helly argument and one_coordinate. [LocalSigned.lean](../TP01/verification/LocalSigned.lean) checks local_iff and binary_iff. [SignedThemes.lean](../TP01/verification/SignedThemes.lean) checks exact_classes and coarsest_iff. The three results differ in quantifiers and informational scope. In particular T12b should not be extended to arbitrary newly designed questions, nor should “coarsest” in T12c be read as fewest labels.
