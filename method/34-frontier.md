---
id: TP01-T34
type: theorem-with-proof
subject: "Can seeing the initial answers save one further request to a reviewer?"
depends_on: [TP01-T33]
status: "Lean checks both sharp bounds for arbitrary binary follow-ups to existing sources. The other two consultation rules have written proofs and exhaustive checks."
keywords: [cross-checking, adaptive queries, scope of delivery, binary responses, epistemic dependence]
---

# Different costs of delivery with the same reviewers

## 1 What the test measures

Continue [T33](33-retest.md) with n possible objects, n named judgements and n sources, $n\ge3$. Object x makes precisely item x false and every other item true. Source i initially reports only item i. Over the entire consultation at most one source may lose reliability. It may choose any answers in its successive reports. The others know the relevant facts and answer truthfully. **No fresh independent opportunity for error is assumed for each report.**

Deliver downstream a list of $t$ distinct true judgements, $1\le t<n$. Write $r=n-t$. If m candidates remain, $n-m$ judgements are usable in common. Delivery is therefore possible precisely when every observation leaves at most r candidates. Let b be the worst-case number of follow-up checks. Each returns just one binary answer and must be entrusted to a specified source.

- **Original columns only.** Ask one of the original judgements. Repeated requests to the same source are allowed.
- **Arbitrary binary questions.** Ask any predefined dichotomy about the actual object, such as whether it is Z or X. This requires sources competent to check the relevant compound proposition. A complex dichotomy and a simple judgement each count once. Counting binary responses gives no basis for assuming savings in person-hours, proof costs or total costs of trust.
- **Fixed.** Specify all follow-up sources and questions before receiving any further answers.
- **Adaptive.** Earlier replies may determine the next question. Fewer requests are permitted, or one can pad a plan with repetitions that do not affect the result.

> **T34.** Under these conventions the table gives the minimum b required for the guarantee. The lower bounds even allow a fixed plan to schedule its follow-ups after seeing the initial replies. All fixed upper bounds given can be scheduled before any initial replies.

| Available sources and questions | Fixed | Adaptive |
|---|---|---|
| Original n sources, original columns only | $t$ except 3 for $n=3,t=2$ | $t$ |
| Original n sources, arbitrary binary questions | Least nonnegative integer b with $n+b\le r\,2^b$ | Least nonnegative integer b with $n+1\le r\,2^b$ |
| One further source sharing no failure domain, arbitrary binary questions, still at most one failure overall | Least nonnegative integer b with $n\le r\,2^b$ | Same as fixed |

The difference between the last two rows comes from the interaction of information and scope of delegation. Once initial reports show that some old source has failed, the **new source** need no longer be treated as simultaneously failing. This guarantee disappears with two simultaneous failures or a shared questionable table of labels.

## 2 Why the hardest initial case is all yes

Exactly one initial no uniquely determines the actual object. With exactly two initial no answers their two indices are the actual object and the failed source in an unknown order. Other sources must be normal. Three or more no answers violate the model and should be reported as a conflict if encountered. With all yes, every index x could still be the object, but under that explanation the failed source must be precisely x.

**Reduction for a fixed list.** Suppose the same full response fits two rows x and z with $x\ne z$. They differ at initial reports x and z. For compatibility, the failures of the two explanations together must cover exactly x and z. Therefore any follow-up to a third source must have identical normal replies on both rows. For all compatible rows replace each later bit reported by source d with the normal value required on that bit by any compatible row other than d. The pairwise argument guarantees agreement. If there is no requirement, choose arbitrarily. This reproduces the original candidate group with initial replies all yes and may even add candidates. Conversely, all yes is itself one initial response. This comparison concerns worst cases only. It does not suggest that rewriting records preserves actual history. See `fixed`, `enlarge` and `all_iff` in [WholePlan](../TP01/replay/consult/WholePlan.lean).

## 3 Restriction to the original columns

Start from all initial yes answers and follow the path of all affirmative follow-ups. Each column queried eliminates at most the row bearing that column’s index, so $b\ge t$. When $r\ge2$, choose any t distinct columns and have each checked by a source other than its original one. If all answers remain affirmative, at least t rows are eliminated. A negative reply leaves only the indices of the column and of the source answering it as possible objects. Thus at most two rows remain. Initial replies other than all yes had already left at most two.

The case $r=1$ requires unique identification. A fixed arrangement works if and only if for each pair of rows x and z some third source rechecks one of x and z. See `full_iff` in [Crosscheck](../TP01/verification/Crosscheck.lean). For $n\ge4$ form a cycle of length at least three using just the first $n-1$ indices. Have each source check the next column. If the row pair includes the last index, the other column is checked by a third source. If both are on the cycle, at least one must be checked from outside the pair unless they form a two-cycle. The exception $n=3$ follows from T33b.

With adaptive queries and $r=1$, after all yes ask d to check an i other than d. A yes eliminates i and ensures source i is normal. Use that source for at most $n-2$ further column checks among the remaining $n-1$ possibilities. A no leaves only d and i, which a third source distinguishes in one question. Two initial no answers also need only one follow-up. This special subproblem overlaps with Wildon’s work, as discussed in §7.

## 4 Why fixed binary questions require exactly b additional positions

**Lower bound.** After initial all yes, write the possible responses to b further questions as binary words of length b. Reserve r candidate slots under each of the $2^b$ words. Each object occupies at least one slot for the word of normal follow-up replies. Also, if question j is entrusted to source i, the actual object may itself be i. Changing only reply j by source i still gives a feasible observation. The resulting object–word pairs for different j are distinct from one another and from every normal pair. Thus
$$
 n+b\le r\,2^b.
$$
Multiple questions to a single source would in fact also require allowing simultaneous changes to several bits. This cannot weaken the lower bound. See `separate` and `lower` in [Capacity](../TP01/replay/consult/Capacity.lean).

**Attainment.** The minimum b is at most n since $2^n\ge2n$. Question b different original sources once each. Each source j questioned represents a candidate row on which precisely its own bit is unconstrained. Reserve an edge parallel to coordinate j for it, using two candidate slots.

- For $b\ge3$, with cyclic indices reserve the two words $e_{j+1}$ and $e_{j+1}+e_j$ for j. The former have one 1 each and the latter exactly two. Equality between two words of the latter kind would mean equal j or a cycle of length 2 between j and its successor. The latter is impossible. The edges are therefore vertex-disjoint.
- For $b=1$ one edge suffices. For $b=2$ the inequality and $n\ge3$ imply $r\ge2$. The two edges can use the first and second layers of slots respectively, allowing even a vertex occupied twice.
- Give each of the $n-b$ rows whose sources face no follow-up one unused slot. The total $r2^b\ge n+b$ guarantees enough positions. Read the corresponding response words by columns as b dichotomies. For a queried row choose either endpoint to prescribe its free bit’s normal value. If that row is the actual object, slots have been reserved for all possible replies. Select t indices outside the candidate list to deliver the required judgements.

In [SlotPlan](../TP01/replay/consult/SlotPlan.lean), `reserve`, `restore` and `build` allocate and recover positions. In [Diverse](../TP01/replay/consult/Diverse.lean), `disjoint_lines` and `capacity_iff` supply the cyclic arrangement and small-dimensional boundary cases. The result `TP01.Consult.exact_cost` in [WholePlan](../TP01/replay/consult/WholePlan.lean) allows any finite type W. Finally `named` in [Deliver](../TP01/replay/consult/Deliver.lean) directly targets delivery of k items, with k corresponding to t here.

## 5 With adaptive questions one extra position suffices

After initial all yes, a binary decision tree of depth at most b has at most $2^b$ leaves, with at most r rows per leaf. At least one question is needed since $r<n$. When the object is the first source entrusted with a question, that source can send its own object down **either** root branch. The object occupies places in at least two leaves. Hence $n+1\le r2^b$.

Put $c=r2^{b-1}$. Choose any source d for the first question. Among the other $n-1$ objects take $\min(n-2,c-1)$ to form T and ask d whether the object belongs to T. A yes leaves $T\cup\{d\}$ and a no leaves $W\setminus T$. Both sets are nonempty, both have size at most c and each omits at least one item. Choose an index excluded on that branch for the subsequent questions. That source is necessarily reliable. The same source can repeatedly group remaining candidates for $b-1$ more questions until at most r remain. Two initial no answers and a need for exact identification require just one question to an already reliable source that answered yes.

[ReplyTree](../TP01/replay/consult/ReplyTree.lean) builds the limit of r items per leaf into an inductive data type. A failed source can take either branch each time it is queried. The declarations `split` and `trusted` give the lower bound and the reliable split. In [Adaptive](../TP01/replay/consult/Adaptive.lean), `fewer`, `both` and `active_iff` handle all possible initial responses and recursion. In [Deliver](../TP01/replay/consult/Deliver.lean), `none` and `adaptive_cost` cover the possibility of zero requests. The declaration `delivery` proves equivalence of retaining the permitted candidates at a leaf and delivering t named true judgements.

## 6 With one extra independent source

The n candidates after all yes give the lower bound $n\le r2^b$. Partition the objects into groups of at most r and have the new source report all bits of the group number at once. With all yes or two initial no answers, one original source must already have failed. By assumption the new one is normal. With exactly one initial no the actual object is already known, so ignore the new source. A new source may in practice be costly and must be competent to verify these dichotomies from the material supplied.

For recovery of the full table take $r=1$. The figures below count only follow-up responses.

| n | Fixed original columns | Adaptive original columns | Fixed binary | Adaptive binary | Binary with additional source |
|---:|---:|---:|---:|---:|---:|
| 3 | 3 | 2 | 3 | 2 | 2 |
| 4 | 3 | 3 | 3 | 3 | 2 |
| 5 | 4 | 4 | 3 | 3 | 3 |
| 6 | 5 | 5 | 4 | 3 | 3 |
| 8 | 7 | 7 | 4 | 4 | 3 |

An extra source sometimes saves requests and sometimes offers no gain. Freedom to adapt later questions saves the same one request as an additional source for n = 6 but cannot substitute for it at n = 8. With different prices, delays or multiple common failures the table supplies no optimal organisational scheme.

## 7 Relation to earlier results and scope of checking

**Prior work.** [Hamming 1950](https://doi.org/10.1002/j.1538-7305.1950.tb00463.x), p. 155, gives the argument for correcting one error at minimum distance three and Table V. Treating all replies of one source as a single coordinate in T33b, unique identification requires any two rows to differ at three sources, precisely this familiar distance condition. When one source can err on several bits simultaneously, treating **each question** as a separate coordinate with only a single bit error possible overall changes the model. By comparison the one-lie game of [Ellis, Ponomarenko and Yan 2008](https://doi.org/10.1016/j.disc.2007.09.052) constrains candidate survival by the number of lies among replies. This distinction rests only on the published abstract here.

[Wildon 2016](https://doi.org/10.1016/j.disc.2016.05.007), [author’s manuscript](https://arxiv.org/pdf/1412.4247v1), pp. 1–2, Theorem 2 and §6, studies adaptive questions addressed to one person concerning another’s identity. When unreliable parties can freely give true or false answers, at least one is known to exist and reliable parties are a strict majority, finding an unreliable party takes $n-1$ questions in the worst case. The initial all-yes scenario here with original columns only and $r=1$ corresponds precisely to his special case with at least $k=n-1$ reliable parties and an unreliable party indeed present. A true column means the other party is not at fault, so exchange yes and no. Permitting self-queries does not affect the lower bound since a yes then remains possible for every actual object. The count for this special case belongs to the earlier research.

**Contribution here.** In an explicit object-reuse problem, vary four conditions together. How many true statements must be supplied? Must checks be scheduled in advance? May one ask arbitrary binary questions? Is an extra source available? The study derives and checks the exact consequences of those changes. The works inspected did not supply this whole table or its application to Problem 741. This distinction rests on a limited search, without a worldwide priority claim.

**Falsifiability.** A legal list below the stated lower bound under the given arrangements can be tested item by item by specifying each entrusted source, each dichotomy and the delivery set for each response. Additional metadata carrying verification clues, source-determined reply lengths or informative refusals all change the observation space. Conversely, if specialists can redo only their original column, the all-yes initial answer in T33 can recur unchanged arbitrarily many times. Neither the headcount, total replies nor total correct proofs on its own tells readers what suffices.

**Checks.** The [run record](../TP01/evidence/consult.json) lists 40 axiom queries over eight modules including four repeat checks of T33. Lean proves the two sharp bounds for fixed and adaptive arbitrary binary questions using original sources alone. The fixed result `named` takes $0\le b\le n$, sufficient to determine the minimum. The rows for restriction to original columns and addition of a source have the written derivations above. Independently [frontier.py](../TP01/verification/frontier.py) checks the fixed upper bounds for all $1\le t<n$ with $n=3,\ldots,12$, enumerates candidate requests with one fewer query for $n=3,\ldots,5$ and recomputes optimal adaptive depth by traversing states and legal branches for $n=3,\ldots,8$. See [individual values](../TP01/verification/frontier-results.json). Separately [retests.py](../TP01/verification/retests.py) checks pairwise separation in the construction for $r=1,n\le128$. Enumeration does not carry the burden of a general proof outside these ranges.

**Back to epistemology.** The origin of a new source requires a nonmathematical investigation. Repositories sharing one formal statement cannot count as the two kinds of sources in the last row for failure by mistranslation of the question. Conversely, two checks of the same proof text can still add value by independent tool runs. Ask separately which failure is ruled out. No actual peer is cast here as a liar and no error probability is assigned to an actual project.

