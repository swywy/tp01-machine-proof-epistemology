---
id: TP01-T11
type: argument-and-theorem
subject: "Which witness can an existential proof value identify?"
status: "Local Lean 4.27 checks cover the general criteria, two actual constructions and the informational difference"
depends_on: [TP01-T9, TP01-C741-X, TP01-C741-B]
keywords: [definitional equality, proof irrelevance, existential quantifier, mathematical explanation, epistemic dependence, data types, technological mediation]
---

# Why two equal proofs in Lean can call for different accounts to readers

## 1 An identification task differing by one bit

An editor receives a theorem asserting existence of a complete additive basis A of order two that cannot be partitioned into two parts whose self-sumsets both have bounded gaps. Write $P(A)$ for this requirement. The editor also wants a short note telling readers whether **the set used in that original proof** can serve again as a counterexample to the positive natural-density version. Denote that use by $N(A)$.

First make a seemingly minor design choice. The editor can pass only the existential proof value to a later function, or pass the set used in the proof together with a proof that it meets the requirement. In Lean 4.27 the former is a proof of $∃A,P(A)$ and the latter an element of the subtype $\{A\mid P(A)\}$, written Subtype P in the code. Either delivery suffices to use the existence assertion in a later theorem. The second also retains this particular A as data.

The [official manual, §4.2](https://lean-lang.org/doc/reference/4.27.0/The-Type-System/Propositions/) and [§19.3 on quantifiers](https://lean-lang.org/doc/reference/4.27.0/Basic-Propositions/Quantifiers/) explain that proofs of the same proposition are definitionally equal in Lean. Compare [§20.20 on subtypes](https://lean-lang.org/doc/reference/4.27.0/Basic-Types/Subtypes/) and the [original comments on Exists in this version](https://github.com/leanprover/lean4/blob/db93fe1608548721853390a10cd40580fe7d22ae/src/Init/Core.lean#L306-L333). **Proof irrelevance and the inability to recover the original witness from a bare existential proof are established facts.** The question here is narrower. If we need only preserve one subsequent mathematical judgement about the set without retrieving the set itself, is there still an informational difference?

## 2 Criteria

Let $C=\{x:A\mid P(x)\}$ and let $e:C\to(∃x,P(x))$ forget the data and hand over only the existential proof. Consider a judgement $q:C\to B$ about the original record. B may be an ordinary data type or the type Prop of propositions. Use Lean’s usual classical foundations without requiring the following functions to be effectively computable.

> **T11a.** There is an ordinary function $f$ satisfying $f(e(c))=q(c)$ for every c if and only if q is constant on C.

**Necessity.** For any c and d, $e(c)$ and $e(d)$ prove the same proposition and are definitionally equal, so substituting them into the same function yields equal outputs. Thus $q(c)=q(d)$. This direction requires no axiom of choice.

**Sufficiency.** From an input existential proof classically choose an admissible object. Combine it with a proof of admissibility to form $c'$ and return $q(c')$. Constancy ensures the desired answer. [Classical.choose](https://github.com/leanprover/lean4/blob/db93fe1608548721853390a10cd40580fe7d22ae/src/Init/Classical.lean#L18-L36) can perform this mathematical choice. Existence of the function guarantees neither that it compiles into a recogniser nor that its choice is the original object.

Taking q to be projection of the original object shows that recovery can be guaranteed only when there is at most one admissible object. With none, there is no input and the mathematical conclusion holds vacuously. When q concerns only a property of the original object, constancy is weaker but still substantive. A property mathematically true of every witness can be transmitted without recovering the witness.

> **T11b.** When several responses are admissible, let $R(c,b)$ mean that b is an acceptable response for record c. From the existential proof alone an acceptable answer can always be selected if and only if, whenever witnesses exist, there is a b suitable for all admissible records.

This is a concrete technical implementation of [T9](09-use.md). One direction uses definitional equality to substitute the same item across records, the other chooses a common option. See same_output, accessible_iff, recover_iff and usable_iff in [Erasure.lean](../TP01/verification/Erasure.lean). If a dossier accepts only certain witnesses, include that restriction in the specification before applying the result. An unchecked verbal convention may not function silently as an input.

## 3 One existential proposition, two concrete constructions

[Records.lean](../TP01/replay/profiles/Records.lean) forms zRecord and xRecord from [Z](../cases/741-basis.md) and [X](../cases/741-exact.md) respectively. Both satisfy P. The former fails N and the latter satisfies N.

| Check | Result | Significance |
|---|---|---|
| Check hZ and hX | Same type ∃ A, Required A | Both answer the original existence question affirmatively |
| checked_equality | hZ = hX by rfl | Definitional equality of the proof values |
| records_differ | ¬ N zRecord.val and N xRecord.val | Correctness of the subsequent inference genuinely differs |
| no_recovery | The original object cannot always be recovered from the existential proof value | An instance of the general property |
| no_N | The existential proof value cannot always yield a proposition equivalent to N of the original object | Even suitability for this use is lost |
| keeping_data | Projection and N are both explicitly definable on the original record | Keeping the data allows expression of the task. No decidable test for arbitrary sets is supplied. |

The key part of this instance takes only a few lines of code.

~~~lean
theorem checked_equality : hZ=hX := rfl

theorem no_N :
    ¬∃ f : (∃ A, Required A) → Prop,
      ∀ x : Subtype Required, f (erase x) ↔ N x.val := by
  rintro ⟨f,h⟩
  exact records_differ.1 ((h zRecord).mp ((h xRecord).mpr records_differ.2))
~~~

**Why the contradiction goes through.** The innermost step transfers affirmative evidence about X to the result of f. That result can be fed directly to the reverse implication for Z because the two existential proofs are indistinguishable as arguments here. This would give N for Z as well, contradicting the checked negation. No string comparison, proof length or model guess about terminology is involved.

## 4 Testing the strongest objection against the source

**Objection.** Real proof libraries have declaration names, files and proof bodies. A skilled user can see which set was used.

**Check.** Print the two declarations separately. In this case their introduction terms are respectively

~~~lean
Exists.intro Z zRecord.property
Exists.intro Exact.CounterexampleA xRecord.property
~~~

The objection fully defeats the assertion that Lean makes witness provenance permanently unrecoverable. The argument here rules out only functions taking **ordinary existential proof values** as input. Inspecting the source text, syntax tree, declaration name, separately supplied metadata or an independent index adds input. Some proofs obtain the object indirectly through general existence lemmas or choice, so one print command may still reveal no concrete algorithm. Seeing different introduction terms in the two declaration bodies here does not license generalisation to all proofs.

**Two responsibilities compared.** If authors promise only existence, supplying hZ suffices. If a database also invites readers to transfer the original example to the natural-density question as a counterexample, it needs at least a record distinguishing these two sources. That record could be short, for example a checked field listing the use. New questions about further properties would require testing the field’s adequacy again. Even retaining the mathematical value of the original set alone may fail to identify the particular lemma used or the team that made the first discovery.

**Philosophical force.** In the same logic and on the same machine, one person can have sufficient deductive grounds for an existential proposition yet lack grounds at the available interface for deciding whether its original example can be reused. The difference can already arise in fully transparent short programs. No conjecture about the psychology of a generative model is involved. The role of technological mediation can be located by changing the type delivered while holding the provable existential proposition fixed. The program result shows where information is lost. Which information readers are entitled to demand remains a matter of context of use, testimony and public convention.
