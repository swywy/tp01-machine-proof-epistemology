---
id: TP01-T40
type: theorem-with-proof
subject: "When are joint identification of a mathematical object and successful local naming interchangeable?"
status: "Lean 4.27.0 checks the general necessary and sufficient criterion and both named examples. The lookup arrangements are thought experiments."
depends_on: [TP01-T36, TP01-C741-P, TP01-C741-FIVE]
keywords: [mathematical logic, mathematical knowledge, co-reference, names, de re, de dicto, versions, local information, proof assistants]
---

# Is selecting the same object equivalent to entering the right names in two catalogues?

## 1 Two commissions

Give the editors of two projects the following two commissions. Neither permits consultation at the moment of sign-off.

1. **Select an object.** Each designates a particular mathematical object on the basis of what they see. Both must select the same object and it must be on the current authorised list.
2. **Make a catalogue entry.** Each enters a locally permitted instruction on the basis of what they see. The lookup results must refer to the same object and it must be on the current authorised list.

With an agreed fixed dictionary, even two editors using different words can translate between these commissions. The component criterion in [T36](36-joint.md) directly addresses the first. Now remove the dictionary assumption. When a name can change its reference with the version, control over names can differ from control over the objects named.

There is a practical motivation. In the [two originals](../cases/741-provenance.md) for Problem 741, `CounterexampleA` occurs under different full namespaces but designates the same set after alignment. Conversely the original source and the registry imported on the receiving side of the port both have the full name `Erdos741.erdos_741.variants.lower`. One declares a negation, the other lists the positive statement and ends with a placeholder. Readers with the full projects and commits can distinguish them. We deliberately study a handover with less information, without attributing the menus or restrictions of the next sections to the actual repositories.

## 2 What criterion can we give?

Write w for a situation and $x(w),y(w)$ for what the two offices see. Fix a nonempty object domain A. Let $J_w⊆A$ comprise the objects authorised and supported by evidence in that situation. Let $p_w:I⇀A$ and $q_w:K⇀A$ be the two local catalogues. Lookup fails where there is no corresponding entry. Local rules must depend only on what the respective office sees. We allow different input symbols on the two sides, aliases with the same reference and variation in reference across situations. The **general pattern** of catalogues and authorisations is known. The actual situation may be unknown.

- M(J) means that f and g exist such that $f(x(w))=g(y(w))∈J_w$ for every w. This is object selection.
- C(J) means that u and v exist such that $p_w(u(x(w)))=q_w(v(y(w)))∈J_w$ for every w, with both terms defined. This is catalogue entry.
- If a pair of catalogue rules yields the same object on both sides in every situation, write $t(w)$ for the result. Set aside authorisation for now. Call t an **outcome table that the two offices can jointly designate**.

> **T40.** For M(J) and C(J) to be interchangeable for every assignment J of authorised lists to situations, the following conditions are individually necessary and jointly sufficient.
>
> **A Designation.** For every fixed object a, the offices can choose local rules designating a in every situation. The rules may vary with the object to be designated.
>
> **B Constancy.** For every outcome table t that the two offices can jointly designate, if $x(s)=x(w)$ or $y(s)=y(w)$, then $t(s)=t(w)$.

A is equivalent to M(J) implying C(J) for every J. B is equivalent to the reverse direction. A particular contract J may still be assessed directly without both conditions holding. Constancy concerns two possible situations indistinguishable to either office. It imposes no requirement to select the same object across publicly changed versions which both sides can distinguish.

**Proof of A.** Necessity follows from the lists $J_w=\{a\}$ singling out each object in turn. For sufficiency, choose a working pair of rules $u_a,v_a$ for each a. Suppose f and g implement M(J). When Alice sees x take the value i, she enters $u_{f(i)}(i)$. When Bob sees y take the value j, he enters $v_{g(j)}(j)$. In the same situation the subscripts coincide, so both designate the same authorised object. For arbitrary domains this uses classical choice. We make no claim to a computable protocol.

**Proof of B.** Given a t that the offices can jointly designate, take $J_w=\{t(w)\}$. If object selection is possible, each office uses its own observations, so any two situations indistinguishable to either office must carry the same t value. Conversely, if t satisfies B, assign to every observation of Alice its unique t value and do the same for Bob. Complete unused observations arbitrarily. Thus every object table attainable by successful catalogue rules is attainable by direct selection rules as well.

**Restricting contracts in advance.** An institution may accept only $J_w⊆H_w$. For each commission list all the outcome tables it can attain within H. Feasibility of one commission implies feasibility of the other for every such J if and only if the first set of tables is included in the second. A table attainable only by the former refutes the implication when used as a row-by-row singleton J. Conversely use the same table. If the institution forbids such tightening, necessity can fail. For example, where a contract always asks only whether one may choose any volume, both protocols might always choose a volume without being able to choose the same one.

## 3 Two different failures

The object domain here comprises only $B^+$ and X, labelled 0 and 1 in that order. Both are complete additive bases of order two and both serve as obstructions for N and G. Only X also refutes the L version. In Lean, `Duo` is a subtype consisting of the two actual sets. `eligible` checks their common uses and `distinguish` checks that the truth value for L distinguishes the objects within this domain.

### 1 Object selection without guaranteed successful entry

Alice sees only bit i, Bob only bit j. All four cells are possible. Each person has two slots to enter. Alice’s 0 and 1 always return $B^+$ and X respectively. Bob’s slots are interchanged only when $i=j=1$. Both objects are always authorised.

| Alice sees i / Bob sees j | 0 | 1 |
|---|---|---|
| 0 | Enter the same slot | Enter the same slot |
| 1 | Enter the same slot | Enter different slots |

For object selection both can choose X. For slot entry the first three cells require $u(0)=v(0)=u(1)$ and $u(0)=v(1)$, but the last requires $u(1)≠v(1)$. No rules work. Every cell is bijective. Whatever either office enters, the resulting object meets N and G. The only difficulty is guaranteeing co-reference. If Alice may send i to Bob, he knows when to interchange the slots. One bit suffices to designate either fixed object. No signal error is assumed.

### 2 Successful entry without grounds to claim object selection

There are two situations s and neither party can tell which obtains. Each office has three commands, “take $B^+$”, “take X” and “take the current attachment”. For s equal to 0, the current attachment is $B^+$. For 1 it is X. The commission expressly permits only the current attachment. Both can comply by entering “take the current attachment”. Direct object selection would require each person to choose different objects on identical observations, which is impossible. Here A holds and B fails.

Asking whether the attachment refutes the L version reveals the risk. The two references agree in both cases, yet the right answer varies with s. Permission to pass on files across versions does not automatically authorise transferring a previously established use for L to a new file.

**Testing an excessively strong remedy.** There is no need to ban all varying names. Remove Bob’s “take the current attachment” command. He can still designate both fixed objects stably. Alice retains her varying command. Every jointly designated result agrees with Bob’s fixed selection. Both conditions therefore hold. Conversely where each office has at most one name per object in each situation, A already implies B. If a successful rule designates a in situation s, it must use the same name there as the rule that stably designates a. Across a step indistinguishable to either office that office’s name stays fixed and the other must agree in reference. The result therefore remains a.

## 4 Records for rechecking and related work

In the [general theorem](../TP01/verification/Naming.lean), `names` uses `Option` for the possibility of a missing entry. `refinements` covers restricted contracts, `object_test` links to T36, and `forward`, `reverse`, `replacement` and `no_alias_iff` give the criteria above. The [two instances](../TP01/replay/Commands741.lean) import `Joint741` directly, without assuming that the actual sets are distinct. `full_menu`, `distinct_slots`, `same_object`, `no_slots` and `hint` correspond to the first example. `stable_names`, `use_current`, `cannot_select`, `varying` and `one_alias_enough_to_keep` correspond to the second and the counterexample to the proposed remedy. See the [log](../TP01/evidence/naming.txt) for 9 general checks and 15 instance checks.

The [exhaustive recomputation](../TP01/verification/naming_examples.py) recovers the outcome tables both by enumerating rules and by seeking common instructions for each observation class. In two situations, each office may see either a constant or the actual situation. Two possibly undefined instructions on each side give $4·3^8$ systems, and three total instructions give $4·2^{12}$. In the four-cell example, picking a permutation for each side in each cell adds $2^8$ systems. Choose freely from the four subsets of the two objects in each situation, including the empty list. This gives 42,884 labelled systems and 747,584 system–contract pairs. Both tasks are feasible in 106,452 pairs, only object selection in 221,194, only catalogue entry in 14,028 and neither in 405,910. See the [details](../TP01/evidence/naming-examples.json). The encoding affects the frequencies. They have no statistical significance for actual institutions or readers.

[Wang and Seligman](https://arxiv.org/pdf/1805.03852v2#page=5) already distinguish non-rigid names and fixed variables in epistemic logic. [Rosicka and Severini](https://arxiv.org/pdf/1608.06661v1#page=4), Theorem 1, give the condition for consistent labelling around a cycle. The single transposition of the first example gives precisely the case with no fixed point. [Chitnis et al.](https://doi.org/10.1137/15M1032077), p. 1193, Definition 22 and Lemma 23, already treat partial permutation constraints without deletions and the propagation of root labels. With aliases a fixed instruction at one endpoint may admit multiple instructions at the other, so the uniqueness property need no longer hold.

Our claim concerns when these two forms of delivery are interchangeable across a family of authorisations and how their two failures differ in their implications for registries. We claim no discovery of non-rigid reference, a theory of cycle consistency or a new semantics of trust. Mathematical existence of a rule leaves open whether editors have learnt and adopted it and have reason to trust it. See [§14 of the discussion](../argument/dispute.md).
