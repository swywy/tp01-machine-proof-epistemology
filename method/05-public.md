---
id: TP01-T5
type: theorem-with-proof
status: "Checked in Lean 4.27.0, with separate enumeration of all row sets"
subject: "Minimum information for a uniform public answer"
depends_on: [TP01-T1]
keywords: [public assertion, explainability, information retention, deferral, counterexample]
---

# What information can be omitted when reporting only yes, no or defer?

## 1 Why specify the service promised first?

Write $x$ for a full dossier, $g(x)$ for its public record and $A_x$ for the acceptable actions after a specified review question. If for every record value $y$ the acceptable actions of all dossiers producing that record have a common element, a suitable action can be selected from the record. The converse is immediate. For finitely many input dossiers there is no choice issue. For the general case see safe_iff in [Public.lean](../TP01/verification/Public.lean).

If deferral is always permissible, a constant strategy meets a requirement of safety alone. We therefore explicitly require **neither overstatement nor omission**. Whenever the original dossier under the agreed assumptions permits a determinate answer, it must be possible to report it. An institution entrusted with maintaining an answer catalogue promises that readers can retrieve results already obtained. Permanently withholding all results may avoid misreporting but fails that commission. Individuals who have made no such commitment can adopt more cautious strategies in view of the risk.

This commitment makes the correct response unique. The necessary and sufficient condition is that all original dossiers producing the same public record require the same response to the query. See exact_iff and abstain. If two dossiers with different responses are merged, any deterministic decoding errs in at least one case. Even with randomisation, if the correct actions are mutually exclusive, their success probabilities sum to at most 1, so the error probability in at least one case is at least one half. This is a conditional worst-case bound without a prior over dossiers.

## 2 Simplifying the actions

Fix a review policy and let $U⊆\{0,1\}^R$ consist of the answer vectors still feasible. Here the bits directly represent yes and no for the readings and $R$ is nonempty. Neither an intact baseline nor intersection closure is required. The target for a uniform yes is the all-ones row, and for a uniform no the all-zero row. Defer otherwise, including when there are no rows. Internally one should still distinguish conflict from provisional indeterminacy. Making this distinction publicly would change the minimum information required.

Given coordinates $L⊆R$ and prescribed values $a|_L$, retain all agreeing rows. Target $s$ is permitted only when the surviving set is **exactly** $\{s\}$. If $a$ disagrees with $s$ on $L$ the target is already excluded. Only compatible updates need consideration below.

For a rival row $v≠s$ define its disagreement set $\Delta_s(v)=\{i:v_i≠s_i\}$. Write $\mathcal D_s(U)$ for the inclusion-minimal disagreement sets among rivals in $U$.

> **Theorem T5.** For each target $s$ to be reported, retaining exactly two kinds of information suffices for all common coordinate updates. The first is whether $s∈U$. Only when $s∈U$ is the second needed. Retain $\mathcal D_s(U)$ in that case. Two dossiers require identical public responses to every update if and only if these records agree.

**Proof.** After a coordinate update $L$ compatible with $s$, reporting $s$ is permitted if and only if $s∈U$ and $L$ hits the differences between each rival and $s$. Hitting the minimal differences hits them all. Conversely, fixing all coordinates to $s$ reveals whether $s∈U$. If it is present, for any $F⊆R$ fix values agreeing with $s$ on $R∖F$. Reporting $s$ is impossible exactly when some rival’s differences are contained in $F$. The minimal members among all such $F$ are precisely $\mathcal D_s(U)$. See signed_iff, hits, grant_rival and public_iff in Public.lean.

**When only some coordinates can be fixed.** For a downward-closed family of available coordinate sets, retain for each target just the minimal available sets already sufficient to exclude every rival, provided the target is present. An absent target and one whose rivals cannot all be excluded within the allowed range both lack a usable witness and may be left undistinguished. See restricted_iff. This version has no need for a test asking to be told all the answers first.

**Precise meaning.** These records give the coarsest classification by equality of responses. Equivalent encodings and redundant representations easier to inspect are admissible. The count of minimal sets does not measure the minimum number of words a human must read. Efficient enumeration is not promised.

## 3 Different updates or actions change the result

1. With **arbitrary predicates on rows**, whenever $s∈U$, the predicate allowing only $s$ or $v$ detects any rival $v$. If $s∉U$, every predicate test for this target fails. When both uniform targets are tested, row sets missing both endpoints can still be merged. All other row sets are distinguishable. See predicate_iff.
2. If one must also **report conflict**, fixing all coordinates to $v$ reveals whether it is present. This task requires the complete row set. Merging conflict and deferral serves only to show a lower bound for the weaker task. It cannot support a claim that empty evidence proves a proposition.
3. To **report whether an answer remains possible item by item**, fix every value except one and ask whether the last can take a prescribed value. This tests possibility of a full row. The stronger tasks of T2–T4 then apply. If replies are limited to yes, no and defer, a single deferral cannot distinguish absence of rows from possibility of both values. Further analysis is required. See [T8](08-scopes.md).
4. If **versions will be merged**, a previously absent target can enter the judgement through another version. Rivals of an absent target can then matter. See [T6](06-versions.md).

## 4 An omission example and enumeration

Take $U=\{111,110\}$ and $V=\{111,110,100\}$. The all-no row is impossible in both. For the all-yes target, 110 disagrees on the third item, 100 on the second and third. The latter difference includes the former and is redundant for a uniform response. No common coordinate update distinguishes the dossiers by these public responses. If the second item is first established as 0, the former has no row and the latter still has 100. They differ in **consistency**.

[public.py](../TP01/verification/public.py) checks the theorem for all row sets and coordinate assignments under one policy. It builds a two-way mapping between direct response tables and disagreement records, going beyond comparing the number of classes. See [public-results.json](../TP01/verification/public-results.json) for full output.

| Readings | Row sets including the empty set | Current uniform response only | Fix up to 1 | Fix up to 2 | Unrestricted coordinates | Arbitrary predicates |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 4 | 3 | 4 | 4 | 4 | 4 |
| 2 | 16 | 3 | 10 | 13 | 13 | 13 |
| 3 | 256 | 3 | 28 | 84 | 101 | 193 |
| 4 | 65,536 | 3 | 82 | 1,110 | 3,938 | 49,153 |

The last column follows from $3·2^{2^r-2}+1$. Predicates were also enumerated individually for the first three rows. There was no exhaustive enumeration of predicates for four readings. With one reading, “up to two” can of course fix only that one.

Now take two readings and three named sources in the normalised class of T2. With no new coordinate facts, reporting only the uniform response gives 3 classes for all anonymous budgets and 18 for all named failure scenarios. Itemwise answers give 9 and 324 classes respectively. The two conventions must be kept distinct. Allowing one coordinate fact of either value in any named scenario already raises the weaker task to 3,529 classes. Allowing all coordinates gives 5,832. The counting unit is a **behavioural equivalence class** of full dossiers.
