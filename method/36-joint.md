---
id: TP01-T36
type: theorem-with-proof
subject: "Can two reviewers independently identify the same object on the evidence each sees when issuing a joint answer?"
status: "Lean checks the general criterion and the instance with B⁺ and X. The two sign-offs are hypothetical."
depends_on: [TP01-T9, TP01-T11, TP01-C741-FIVE]
keywords: [machine proof, mathematical collaboration, common information, distributed knowledge, witness identity, technological mediation]
---

# Why might two individually adequate submissions fail to come together?

## 1 Seven situations and two eligible objects

Take two checked sets, B⁺ and X, from [the five-row table](../cases/741-five.md) for Problem 741. Both self-sumsets comprise all natural numbers. Both sets witness the obstruction N for positive natural density and G for bounded gaps. Only X also witnesses L, the obstruction for positive lower density. Even if an application mentions only N and G, the objects cease to be freely interchangeable once we have to carry the name forward into a future question about L.

Suppose the reviewers responsible for N and G can each sign off on their attachment. Each reviewer has one of three lists of authorised sets. They may use B⁺ alone, X alone or either set. Perhaps their institution has checked naming in only one version, or a later manuscript has already fixed its constants. The institution guarantees the lists intersect, but neither reviewer may inspect the other’s list in advance. All seven combinations with nonempty intersection are possible. Fix the time of review. Both agree on the rules and, where communication is permitted, messages arrive as agreed. The table shows all objects they may jointly identify.

| Alice / Bob | B⁺ only | X only | Either |
|---|---|---|---|
| B⁺ only | B⁺ | Outside promise | B⁺ |
| X only | Outside promise | X | X |
| Either | B⁺ | X | B⁺ or X |

We have deliberately introduced no mathematical disagreement. Both reviewers may know **all four properties** of both objects. What varies is the list currently in force. We attribute no such arrangement to reviewers of the actual projects.

**Weaker commission.** Each need only supply a counterexample meeting the requirements of their own post. Each chooses an available item without sending a message. Indeed, each chosen object also meets the other’s mathematical requirement.

**Stronger commission.** The two documents must fix **the same** set, respecting each reviewer’s authorisation. Success is possible in every cell. But let Alice see “either” while Bob receives one of the two singleton lists. Alice is in exactly the same position in both cases, yet the required entries differ. No message of any length sent only from Alice to Bob can tell Alice herself what to enter. The converse holds too. Suppose an editor can first pool the information and send the same bit to each. The rule “enter X if anyone can use only X, otherwise enter B⁺” guarantees success. Without an editor, the parties can each send one bit simultaneously indicating whether X is their sole option, again guaranteeing success.

“X is my sole option” states an authorisation for which a person can be held accountable. For this question, disclosure of that single fact by each party suffices. Handing over every proof, or even the generative model’s entire trace, need not achieve the same if the current lists remain unknown. If the institution already allows someone with access to both records to fill in both fields directly, the restriction on communication in this experiment disappears. If one can obtain supplementary authorisation or freely substitute proofs, the table changes too.

## 2 Necessary and sufficient conditions for agreement

Write $s∈W$ for a situation, including the authorisations and evidence then in force. The range is nonempty. Alice and Bob see $x(s), y(s)$ respectively. Let $J_s$ comprise the alternatives with adequate warrant and authorisation for joint delivery in situation s, drawn from a nonempty set A. A single outcome may include both an identified witness and an account of its properties. Here the requirement is to select the same semantic object. Where the two offices can only enter names whose reference varies by version, the component criterion no longer applies directly. [T40](40-naming.md) gives conditions for interchangeability. The present result also does not cover tasks requiring the parties simply to report different conclusions separately.

Join two situations by an edge just when Alice or Bob, or both, cannot distinguish them. Form connected components under finite reachability, allowing isolated vertices. The possibility of pooling and checking the evidence for any given cell amounts only to $J_s≠∅$. An agreement that both parties can actually implement requires a further condition.

> **T36a.** Two rules f and g fixed in advance achieve $f(x(s))=g(y(s))∈J_s$ for every permitted situation if and only if each connected component C satisfies $\bigcap_{s∈C}J_s≠∅$.

**Necessity.** At least one party has identical inputs at the endpoints of an edge. Their outputs coincide, so the corresponding partner outputs must coincide as well. Iterate along paths. **Sufficiency.** Assign one common option to each component. For any actual input x to Alice, the situations consistent with it are pairwise adjacent and hence in one component. The same holds for Bob. Each takes that component’s option. Unused inputs may receive arbitrary outputs. Finite tables can be checked exhaustively. In infinite spaces classical choice may fail to be computable, and participants may have yet to learn a protocol specified in advance.

In the [Lean implementation](../TP01/verification/Joint.lean), `reach` means agreement on the truth value of every proposition invariant along each edge. In an undirected graph this is equivalent to path connectivity. For the forward direction use the proposition “a finite path leads here from the fixed starting point”. For the converse propagate invariance edge by edge. `components` and `agreement` check equivalence between the component condition and the existence of two local rules. The definition also allows us to ask separately what holds throughout a component without assuming everyone has actually entertained each such thought.

## 3 Which record should each party receive?

Suppose we can add a public mark $m(s)$ visible to both parties. Keep only edges whose endpoints have the same mark. Call a nonempty set U of situations an **obstruction to agreement** if it is internally connected and the intersection of all $J_s$ over U is empty. U need not already be a component of the original graph.

> **T36b.** A public mark guarantees agreement if and only if it is constant on no such U. If the sender observes only $z(s)$, the rule must also take the form $m=h∘z$.

If a U receives just one mark, it remains connected and the component containing it must fail. If a component fails after marking, take the component itself as U. Its edges were present in the original graph and the mark is constant throughout. This gives another description of the least number of public marks. Project these U onto values observable by the sender and colour the values so that each projection contains at least two colours. If a projection consists of a single value, a longer message cannot help. `colouring`, `message` and `sender` check these conditions in turn. Whether recipients trust the sender and who may withdraw the facts employed are separate questions of the kind considered in [T35](35-disclosure.md).

## 4 Relation to prior work

- [Gács and Körner 1973, p. 151, Definition 5 and equations (3)–(4)](https://cs-web.bu.edu/faculty/gacs/papers/commoninf.pdf#page=3) use positive joint probability to construct corresponding reachability classes on both sides, taking the class index as information both sides can determine. The component method here draws directly on that idea. We make no claim to have discovered the theory of common information. We assume no memoryless source and estimate no entropy rate. Our concern is whether a component admits **a common acceptable action** and whether a third party seeing only z can supply what is missing.
- [Halpern and Moses 1990](https://doi.org/10.1145/79147.79161) distinguish distributed knowledge obtained by pooling individual information from common knowledge. They also establish the necessity of common knowledge in the coordinated attack problem, in Proposition 4 and Corollary 6 of the authors’ manuscript. [Moses 2016](https://doi.org/10.4204/EPTCS.215.17), Theorem 3.1, Definition 4.2 and Theorem 4.3, concerns necessary conditions for conscious action and common knowledge when simultaneous action is required. We have no unreliable messenger here. Equal outputs do not entail a requirement to act at the same instant. Information is lost through the division of observation and authorisation. A protocol allowing sequential enquiries, waiting for another party or returning the submission calls for fresh analysis.
- [Habgood-Coote and Tanswell 2023](https://doi.org/10.1017/epi.2021.26) already discuss how checking parts separately relates to understanding how they fit together. The example above gives a machine-checkable distinction. Even if both parties can prove both theorems about either object, lack of access to the correspondence between the current lists can prevent joint reference. Where the institution promises only that a jointly permitted object exists, the guarantee of nonempty intersection may itself suffice. We have no grounds here to conclude that the group lacks all relevant mathematical knowledge.

## 5 Review record

The [instance](../TP01/replay/Joint741.lean) imports the actual `Classification`. `facts` and `different` check the self-sumsets, N, G and L in turn, yielding B⁺≠X. `local_use` and `pooled` prove the two weaker requirements. `no_left_msg` and `no_right_msg` exclude one-way schemes for arbitrary message types. `editor` and `exchange` give concrete one-bit rules. The [receipts](../TP01/evidence/joint741.json) include 7 general items and 14 for the instance. An [independent program](../TP01/verification/exchange.py) uses components to test all 128 binary public markings of the seven cells. Of these, 16 succeed. When each side simultaneously sends one bit, 8 of the 64 pairs of local encodings succeed. These are labelled encodings and each decoder may use its original list. For longer messages in each direction see [T37](37-exchange.md).
