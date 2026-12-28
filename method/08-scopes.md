---
id: TP01-T8
type: theorem-with-proof
status: "Lean checks the general criteria of T8a, T8b and T8c. The cost formula in T8c also has an analytical proof and exhaustive checks."
subject: "Restriction to selected readings, prohibition on asking again and version merging"
depends_on: [TP01-T2, TP01-T5, TP01-T6]
keywords: [discursive context, question relativity, explainability, counterfactuals, information retention, correction]
---

# Does an expert answering only some readings change the minimum dossier requirements?

## 1 Why ask again?

A strong objection is that an expert already specifies the reading being discussed and assumes no responsibility for every reading. A second objection is that when a review gives a whole row of answers as premises before querying the dossier, it is hard to say the dossier supplies new mathematical knowledge. These objections change the **scope of the question** and the **facts one may use**, respectively. This section compares three commitments within one proof model.

After fixing a policy let the row set be $U⊆\{0,1\}^R$, coding yes and no directly. Query scopes form a nonempty family $\mathcal A$ of nonempty $A⊆R$. A common check fixes the items in $L⊆R$ to specified values. If at least one row remains and all surviving rows give $s$ on every item in $A$, answer $s$. Otherwise defer, including in cases of conflict. **Recovery** means that any two distinct original row sets admit a permitted question or update producing different responses. The complete response table thus uniquely determines the original row set. Recovery of an entire dossier in a single query is not promised.

All lower bounds below concern arbitrary row sets. Except where nonemptiness is explicit, they impose no baseline, source, rule or mathematical realisability constraints. When logical dependencies between readings are known, first test the concrete feasible class. The synthetic lower bounds cannot serve directly as data storage requirements for Problem 125 or 741.

## 2 Without other versions

> **T8a Previously verified coordinates may be reused in questions.** With unrestricted $L$, exact responses suffice to recover the full row set if and only if for each binary row $v$ some available scope is constant on $v$.

Viewing query scopes as hyperedges, this means that there is no two-colouring of all coordinates in which every hyperedge sees both colours. If each row has such a scope, fix the entire $v$. Asking whether that value can be reported on the scope tests exactly $v∈U$. Conversely, if a row is mixed on every scope, the singleton row set $\{v\}$ and the empty set give only deferrals. Even with nonemptiness guaranteed, $\{v\}$ cannot be distinguished from the singleton formed by complementing each bit. See fixed and monochrome_iff in [Scopes.lean](../TP01/verification/Scopes.lean).

The test supplies information on **consistency of the dossier with an externally supplied answer**. Checking consistency after receiving a whole row cannot serve as independent mathematical grounds for generating it.

> **T8b Ask only about coordinates not yet supplied as common facts.** Require $A∩L=∅$ and guarantee a nonempty original dossier. Exact responses suffice to recover the full row set if and only if each $i∈R$ can be queried individually as $\{i\}$.

**Necessity.** If $k$ can never be queried individually, compare all rows with the rows fixing only item k as 1 and leaving the rest free. Each scope contains some $i≠k$. The check cannot fix i. Whenever the check is consistent, any surviving row can be changed by flipping that bit, precluding a uniform answer. Both dossiers always defer.

**Sufficiency.** Suppose the two dossiers give the same responses and $v$ belongs to the first but not the second. Take the adjacent row w differing from v only at i. Fix all other coordinates and query only i. If w is absent from the first dossier it will answer $v_i$, which the second cannot do. If w belongs to the second it will answer $w_i$, which the first cannot do. Hence w too must belong to the first alone. Successive bit flips reach every row, implying that the second dossier is empty, a contradiction. The reverse case follows by exchanging dossiers. See edge, move, spread and fresh_iff.

**Boundary case.** Without prior assurance of nonemptiness and with conflict and indeterminacy pooled, all rows and the empty set both always give deferral. Even allowing every individual query cannot distinguish them. A single bit indicating the consistency of the original dossier suffices. The following distinction matters.

- T2 can separately answer “Can the last item still be 0?” and “Can it still be 1?”, thus distinguishing no rows from both values being feasible.
- Here a single deferral can occur in either case. Sufficiency rests on **comparing a series of adjacent questions** and using nonemptiness of the initial dossier to eliminate the last ambiguity.

**Contrast with three readings.** Allow questions about any two items together and no individual queries. Among three binary answers some two agree, so T8a guarantees distinction of all row sets with full reuse of facts. With reuse prohibited, both a dossier with three free coordinates and one with the third fixed as 1 always defer on these questions. Enumerating 255 nonempty row sets gives 57, 224 and 255 classes respectively when 0, at most 1 and at most 2 facts within the scope may be reused.

## 3 General criterion with version merging

A reader may ask about just one scope while retaining uncertainty between earlier versions. For a query $p$, including the answer $s$ being tested, use the following notation.

- $B_p$ comprises rows taking s on every item within the scope.
- $Y_p$ comprises rows passing the common facts and $T_p⊆Y_p$ those passing both local and common facts.
- $C$ is any row set for another possible version. The full set of survivors is $(U∩T_p)∪(C∩Y_p)$.

The answer s requires a nonempty full set of survivors contained in $B_p$. Here $T_p,Y_p,B_p$ may even be arbitrary predicates respecting the stated inclusion. Merger presupposes alignment of the proposition and question polarity for each item. Problem numbers without such alignment need semantic review first.

**Coarsest record.** For each p retain whether s can be reported without adding a version and, only if $Y_p∩B_p≠∅$, whether $U∩T_p⊆B_p$. Read the former with $C=∅$ and the latter by adding a singleton from $Y_p∩B_p$. After common filtering of any actual C, consult the first item if empty, fail if it includes an opposing row and consult the second item if it includes supporting rows alone. The two items therefore suffice and can be recovered from responses. See single, preserve and view_iff in [ScopeMerge.lean](../TP01/verification/ScopeMerge.lean).

> **T8c.** Exact responses recover all original row sets if and only if for each v there is a p with $v∈T_p$ and one of the following conditions.
>
> 1. $v∈B_p$ and $T_p=\{v\}$.
> 2. $v∉B_p$, $Y_p∩B_p≠∅$ and $T_p∖\{v\}⊆B_p$.

The first makes v the sole evidence. The second makes v the sole potential opponent while allowing introduction of a supporter from another version.

**Sufficiency.** In the first case take empty C. Being able to answer s means exactly that v is present. In the second take the permitted singleton supporter. Being able to answer s means exactly that v is absent.

**Necessity.** Compare all rows with the set obtained by deleting v alone. For these dossiers to be distinguishable, v must pass the checks. If the full dossier can answer and the reduced one cannot, deletion must leave no survivors, giving the first condition. If only the reduced one can answer, v alone blocked that answer. Some supporter meeting the common conditions remains after deletion, giving the second condition. See witness, test_pair and merge_complete_iff. The logical requirement is distinguishability of all inputs. Necessity uses just this special class of pairs and sufficiency turns them into a way of reading off individual rows.

## 4 How many local facts are needed?

At most $b$ common facts may fall within the query scope A. Outside it, any coordinates can be verified. Here $b$ is unrelated to the reversal budget of T4. Allow at most $c$ version-specific local facts, with arbitrary coordinates and values. Local facts constrain only one version. Even when they concern a queried coordinate they have not supplied its answer across versions in advance. If an institution prohibits even these checks, apply the general criterion of the previous section separately.

Put $m=|A|$ and let $j=\min(\#0,\#1)$ be the smaller of the two value counts for v within A. Write $x_+=\max(0,x)$. The minimum local budget for v to pass T8c on A and the resulting overall threshold are given by

$$
g_A(v,b)=
\begin{cases}
0 &m=1,\\
(m-b)_+ &m≥2,\ j=0,\\
(m-1-b)_+ &m≥2,\ j=1,\\
\max(j,m-b) &j≥2.
\end{cases}
\qquad
c_*=\max_v\min_{A∈\mathcal A}g_A(v,b).
$$

**Proof.** Every coordinate outside the scope may be fixed in common to its value in v. For the first condition v must be monochromatic on A and all m items must be fixed, giving minimum $(m-b)_+$. For the second choose the proposed answer s. At least one position of v opposes s. No common fact can fix an opposing position since the other version would then be unable to supply a supporting row.

If a position within the scope remains free, flipping it gives another row passing the checks. That row must take s everywhere within the scope. Hence v has exactly one opposing position, the only free position. The other $m-1$ positions all agree with s. At most b can use common facts, leaving a local requirement of $(m-1-b)_+$. This is attainable. An individual query needs no local facts.

With at least two opposing positions, flipping any free position would still leave opposition. Thus all positions must be fixed. Opposing positions require local facts and at most b remaining positions can be fixed in common. The minimum is the larger of the opposition count and $m-b$. This is attainable. Choose s to agree with the majority value of v to minimise opposition. For a monochromatic v, testing the opposite s costs m if $m≥2$ and fails to improve on the first condition. Finally choose the cheapest scope for a given v, then take the worst value over all v to obtain the formula.

**Example.** If only all six items together may be queried, for b from 0 to 6 the minimum c is 6, 5, 4, 3, 3, 3, 3 respectively. Whenever some coordinate admits an individual query, permitting arbitrary alternative versions yields $c_*=0$ even with all common reuse prohibited. To test any row, fix every other coordinate and introduce from another version the row opposite on that coordinate alone. The introduced value can be reported exactly when the original row is absent. This explains the difference from T8b, which needs every coordinate to admit an individual query. With strong restrictions on the other possible version, this step cannot be presumed always available.

**Checks.** [scopes.py](../TP01/verification/scopes.py) makes 2,504 classification judgements over all nonempty scope menus and all row sets for one to three readings. It checks 437,760 version merges individually for two readings. For one to six readings it compares full sets against single deletions row by row, checking 35,640 costs. See [scopes-results.json](../TP01/verification/scopes-results.json) for raw summaries. The general theorems have proofs above. The counts serve to detect errors. The program involved no actual reviewers.

## 5 Philosophical significance

An institution can choose and take responsibility for a specified reading. Selection of a reading limits the current commitment. Permission to ask again later limits the revisable commitment. A researcher emphasising that a particular reply did not cite a known answer is discussing the restriction in T8b. An archivist checking whether new evidence is consistent with earlier records has a practical reason for the reuse permitted by T8a. Calling both capacities the same kind of explainability would lead to a mistaken judgement of adequacy for the very same record. T8c also shows that a statement that a particular version passed can generate new informational requirements when that version may coexist with others. None of these claims requires every institution to offer the strongest service.
