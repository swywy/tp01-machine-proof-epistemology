---
id: TP01-T33
type: theorem-with-proof
subject: "Rechecking one item and reconstructing the full table when the source of error is unknown"
depends_on: [TP01-T1, TP01-T9, TP01-T11]
status: "Lean 4.27.0 checks the general criteria and application to three objects. Failure scenarios are stipulated, not observations."
keywords: [epistemic dependence, delegated review, failure, explanatory interface, common usability]
---

# With three potentially reliable sources, whom should we ask a second question?

## 1 Has a report failed or a source?

Passing a dossier downstream can allow people to keep citing it before a problem is discovered. A possible failure of an unidentified source differs informationally from knowing which testimony to withdraw. Retaining the failure domains of T1, ask **before seeing any report contents** whether existing arrangements for asking questions support the promised delivery. When any output from a failed source is possible, how can we rule out a record on which every deliverable option might be inadmissible?

Take scenarios W, report indices I, source domains D, output alphabet V and candidate actions K. The normal value of report i is $p_i(w)$, with sources $D_i$. Permitted source withdrawals are $F\in\Gamma$. The report is guaranteed truthful precisely when $D_i\cap F=\varnothing$. Other reports can take any value, including the true one. Write $S_w\subseteq K$ for the options warranted for delivery to readers in scenario w. The output alphabet is nonempty. Take the action set nonempty too to avoid an irrelevant empty-service problem.

> **T33a.** There is no procedure that always delivers a warranted choice from all the observed report values if and only if for **each** $a\in K$ one can choose a pair $w_a,F_a$ such that
>
> 1. $a\notin S_{w_a}$, $F_a\in\Gamma$.
> 2. For any a, b and i, if $D_i$ is disjoint from $F_a\cup F_b$ then $p_i(w_a)=p_i(w_b)$.

**Proof.** If every choice may be inappropriate on a combination y of reports, find for each choice a scenario and failure set making it inappropriate and admitting that same y. Both conditions must hold. Conversely, for each i use any row still requiring its normal value, or any value if none requires it. The second condition ensures compatibility. This yields a y simultaneously consistent with all those scenarios. Each choice has its own counterexample. If no such y exists, select a jointly admissible action for each record. In [Retest](../TP01/verification/Retest.lean), `uniform`, `obstruction`, `common` and `full` respectively verify selection, obstruction, pairwise confusability and full identification. The infinite case uses classical choice.

T33a bounds the size of the counterexample by the number of actions and shows that the counterevidence for each action can come from a different scenario. When reporting a binary truth value the two opposite answers exclude one another. **One pair** of scenarios compatible with the same record and requiring opposite answers suffices to defeat the guarantee. Delivery of one among several admissible materials may require more rows.

## 2 Can three actual objects create this difficulty?

Take the three named sets Z, S and X of [Problem 741](../cases/741-five.md). Each satisfies $A+A=\mathbb N$. Only one of the following three statements may be given, and it must be identified explicitly. N means that no bipartition gives both colour self-sumsets positive natural density. G precludes both having bounded gaps. P states that both **can** have positive lower density, equivalent to $\neg L$. All three statements must concern the very set in hand. Substitution of a different set, a disjunction of the three or a different property shared by all three are inadmissible.

| Object in hand | N | G | P | Unreportable item |
|---|---:|---:|---:|---|
| Z, construction at scale $100^k$ | 0 | 1 | 1 | N |
| S, SandorA in the supplement | 1 | 0 | 1 | G |
| X, full self-sumset with a lower-density obstruction | 1 | 1 | 0 | P |

Here W represents **loss of object labels**. The sets and attribution can be settled from the full dossier and the three scenarios have actual mathematical witnesses. Readers need not treat truth and falsity of a single closed sentence as two mathematical worlds. Every pair of rows shares an option, all three together do not. This realises the synthetic example of T9 with three actual complete additive bases. [Review741](../TP01/replay/Review741.lean) imports `Classification` and `Crosscheck` without adding the table above as an axiom. The declarations `complete`, `table`, `pairs` and `collective` give the self-sumset, three rows, pairwise and collective results respectively.

## 3 Review arrangements as an assumption

Three sources each originally check only the statement bearing their name. Over the entire consultation at most one source may fail and may then report arbitrary values on every occasion. Normal sources are honest and competent to check the requested columns. The failing source cannot switch during one consultation. One additional check asks a specified source to supply the binary result for a further column. Repeated checks by one source remain within one failure domain. These worst-case test assumptions imply neither one specialist for each actual code file nor independence of the actual projects.

When all three initial reports are 1, all three rows remain possible. Z needs only a failure of source N, S only one of G and X only one of P. Every pair shares a usable item yet each of the three items can fail across the whole group. Asking the same source the same question repeatedly cannot remove this possibility.

> **T33b.** For a fixed list of follow-up checks, delivery of **one** admissible judgement is possible if and only if at least one source checks a column assigned elsewhere. Recovery of **all three truth values** is possible if and only if each source checks at least one column assigned elsewhere. Thus the first requires a minimum of one extra check and the second three.

**Delivering one item.** If the original reports have exactly one 0, the true row is the row with that zero. With two zeros the remaining column is true in every candidate. Three zeros violate the assumptions and call for a conflict report. Only all ones remain. Ask N to check G. A 1 excludes S because in S the error was already at G, so N would have had to answer 0. Hence G is usable. A 0 excludes X because in X the error was already at P, so N would have had to answer 1. Hence P is usable. Other cross-column requests work by permutation. Calling a column confirmed requires these grounds for exclusion. A second source’s word cannot be accepted unconditionally.

**Delivering the full table.** Name possible rows i and j after their missing columns. They already differ at original sources i and j. If one observation fits both rows, the combined failure domains under the two explanations must mask both differences. The third source must therefore be normal in both explanations. Asking it about i or j distinguishes the rows. Otherwise the initial all-ones observation can be made ambiguous by failing i and j respectively and having each failed source copy what the alternative scenario requires of it when normal. The three row pairs require three different third sources. For the general form see `diagnostic`, `forced`, `one_iff` and `full_iff` in [Crosscheck](../TP01/verification/Crosscheck.lean). For the actual objects see `fits`, `answer_one`, `identify`, `all_sources` and the [integration check with the original sets](../TP01/evidence/review.json).

**When readers already know the location of the error.** If only G remains unverified and the others are normal, the N and P columns distinguish the three rows. The three-check lower bound for an unknown location cannot add burdens to an already localised concern. If the original names are preserved and available for checking, a direct lookup can also recover the table. These substantive counterexamples restrict the scope of the norm.

## 4 When follow-ups are adaptive

A single binary response partitions the three candidates after all ones into at most two classes, so cannot restore the whole table. Two suffice. Again ask N to check G first. If the response is 1 then S is excluded and G must now be normal. Ask it to check N to distinguish Z and X. If the response is 0 then X is excluded. Ask P, now necessarily normal, to check N to distinguish Z and S. With two initial zeros, the remaining source reporting 1 must be normal. Have it check a column distinguishing the two candidates. With one initial zero no further query is needed. Thus **letting the first result change who is entrusted with the second check** saves one request in the worst case.

An [independent exhaustive search](../TP01/verification/retests.py) retains both the candidate object and potentially failed source. With three sources there are 64 fixed plans without duplicate requests. There is one empty plan, six plans with one addition and fifteen with two. None guarantees the full table. Of twenty plans with three additions, only eight pass the full-table requirement. Online recursion discards inconsistent candidates anew at each response without looking at the true row to choose the next step. All strategies for the three objects are in the [recomputable data](../TP01/verification/retests-results.json).

**Epistemological significance.** Consulting another person, obtaining another proof and asking current checkers to cross-check can all add material. Whether they complete the invited inference depends on who can still fail together, whether the task is to supply one statement or reconstruct the full table and whether later questions may depend on earlier results. If a specialist cannot check another column or the domains share an unrecorded mistaken definition, this cost table cannot be applied directly in practice. See [T34](34-frontier.md) for a more general boundary and related prior work.

