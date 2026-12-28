---
id: TP01-T9
type: normative-argument
subject: "When readers are entitled to use this counterexample in their next step"
status: "A conditional norm proposed here. Operational consequences are distinguished from normative justification."
related: [TP01-T1, TP01-T8, TP01-C125, TP01-C741-X]
keywords: [transferability of proof, semantics, public assertion, witness, epistemic dependence, technological mediation]
---

# What further commitment does “this counterexample works too” make?

## 1 Begin with the reader’s next step

Consider a public catalogue of mathematical problems that explains to readers what “solved” means there. We study a revisable public answer. Readers may need to do different things with it.

1. **Enter a sign.** Put yes or no in the answer field for the listed readings of the original problem.
2. **Choose an object.** Select one of the concrete constructions delivered by the project for use in a later proof. Subsequent discussion must concern that very set throughout.
3. **Reuse a step.** For example, find two admissible summands in an interval according to the branching rule in the original description.
4. **Make a provenance claim.** State that this step was checked in a specified supplementary file or whether two files came from separate efforts sharing no particular upstream argument.

Even in a mathematical application demanding no explanation, the first two differ. Someone who knows that the required object exists on each reading may be unable to fix a construction while the reading remains unsettled. The third concerns a particular algorithm for the construction. The fourth has historical truth conditions too. A typographical error may persist even in the presence of a perfect alternative proof.

**Normative claim of this study.** For an unqualified answer intended to enable further inference, if the issuer has reason to think that a particular next step is licensed by the public convention, there is a prima facie duty to preserve grounds sufficient for that step or withdraw or narrow the licence before readers make an irreversible choice. Qualified others may hold the grounds. The rigour of review, admissible substitute proofs and versions on which judgement may rest must be specified in advance together with the context of use. Responsibility extends only to invited inferences.

## 2 Why treat this as a responsibility?

**Grounds for delegation.** Authorising readers to omit an independent check places the burden of that check on an answerable source. If in one of two scenarios the issuer admits it cannot rule out, a reader correctly following instructions would infer falsely, the gap exposed is precisely the work omitted in the handover. Even if the reader happens to choose correctly, good luck cannot retroactively supply the missing grounds.

**Symmetry test.** Exchange the scenarios while keeping the definitions, materials and rules available to the reader fixed. An issuer who bars the next step in one case yet permits it unconditionally in the other should identify a relevant difference. This could be an assurance known to a qualified party but unavailable to ordinary readers. Add that assurance to the evidence and repeat the test. Merely knowing in hindsight which case turned out right supplies no transferable ground.

**Counterfactual cost.** A check that has never failed may still have to be retained now. Merging versions, withdrawing lemmas with identical names or revising formal statements in a proof library can change whether an earlier response remains usable. An institution claiming responsibility for corrections should retain records sufficient to distinguish such changes within its commitment. This duty of maintenance follows from the promise for the future. A static theorem published once with clear scope may incur a smaller duty.

**Contestable point.** These grounds presuppose answerability and robustness to relevant counterexamples. Some process reliabilists may allow a highly reliable process to err in individual scenarios that cannot be ruled out. Absolute safety has not been deduced from the practice of giving reasons. Services permitting responses by probability, expected loss or default convention require separate thresholds, grounds for calibration, weights and consequences of failure. The universal test here applies to public records expressly required to remain usable under specified objections. Extending it to judge whether any of a person’s beliefs constitutes knowledge would go beyond its scope.

## 3 When can one record support the same action?

Let $\Omega$ comprise the scenarios against which safeguards remain necessary. Each includes a reading, an evidence version, assurances that may be withdrawn and so on. Let $K$ be the concrete names, formulae or steps that can now be supplied to the reader. Let $S_\omega\subseteq K$ be the options warranted for use in scenario $\omega$. Distinguish the following questions.

- Does the mathematical object exist in general?
- Does this dossier contain a sufficiently explicit name or selection rule?
- When that name is used, are all required proof obligations supported?

In classical mathematics an existence theorem may license “take any such object”. K can then include conditional selection rules. The permission attached to a rule can differ when readers have already fixed a constant c, need to run an algorithm or must attach checkable code. Classical existence proofs cannot all be deemed inadequate in advance.

Write the information visible to readers before the decision as $v:\Omega\to V$. Making **the same** choice on a given visible record requires a function $f$ such that $f(v(\omega))\in S_\omega$. A choice is required only for records realised by at least one scenario. If $\Omega$ is empty, report a conflict separately.

> **T9a.** Such a procedure exists if and only if every realised visible record z has a common usable option throughout its fibre, that is,
> $$\bigcap_{\omega:\,v(\omega)=z} S_\omega\ne\varnothing.$$

For the forward direction take the option already in use. Conversely choose a common element in each nonempty fibre. Finite dossiers allow direct enumeration. For infinite dossiers this existence proof guarantees neither a computable nor an inexpensive implementation. An undertaking to supply an executable method must restrict both K and f accordingly.

With only one visible record the requirement is $\exists k\;\forall\omega$. When readers can identify every scenario before choosing, the requirement is $\forall\omega\;\exists k$. A more realistic intermediate case gives readers the original wording and file number but leaves them uncertain which definition will be revised next. Conditional delivery can resolve some incompatibilities. A condition lacking a corresponding test cannot do so by itself.

> **T9b.** If an arbitrary trustworthy signal may be added, the minimum number of distinct signal values required is a covering number. Write $D_k=\{\omega:k\in S_\omega\}$ for the scenarios served by each k. For every nonempty current fibre V compute the minimum number of sets $D_k$ covering V, then take the maximum over the fibres.

On a fixed V each signal value corresponds to a choice and those choices cover V. Conversely, number each minimum cover of V, reusing the numbers. In each scenario signal the number of a set covering it. This is an existence formula for finite tables. When only certain observations can generate signals, use T9a directly. Adding a new proof may change the option sets themselves. Meaningful semantic clarification and an additional proof are different interventions.

The declarations one and menu in [Decision.lean](../TP01/verification/Decision.lean) check the feasibility conditions of T9a and T9b for arbitrary signal alphabets. The numerical corollary is limited to finite tables. The code assumes K nonempty to supply an arbitrary default action for unrealised signal values.

**What pairwise tests miss.** Three scenarios accept $\{a,b\}$, $\{b,c\}$ and $\{a,c\}$ respectively. Every pair admits a common option, but all three do not. With only binary signs and one correct answer per scenario, pairwise compatibility really does suffice. This explains how a sampling method adequate for an answer field may fail for constructions. The three-set example is synthetic and makes no claim to capture the actual structure of a mathematical problem.

## 4 Evidence transfer and the manufacture of a true biconditional

Suppose the source certificate proves the closed sentence F and the target G has a wholly unrelated proof. From these proofs one can construct $F\leftrightarrow G$. This does not explain which item of information obtained by checking F establishes G. Even a proof using F syntactically may simply introduce it and eliminate it again. This is an objection to taking mutual derivability of closed sentences as the sole standard. Different tasks admit the following graded tests.

- **Truth.** Check the axioms and environment and prove G directly. A wholly independent supplementary proof has value.
- **Transfer.** Specify the correspondence of objects and quantifiers, list the local conditions preserved and derive the target from the source result as input without borrowing the target in advance. In Problem 125, for example, the lower density of any subset is at most that of its parent. Replacing zero lower density of the parent by mere absence of positive natural density defeats this general derivation.
- **Reuse of a designated object or step.** For the same concrete input and identically designated output, check additional conditions and the associated assertion. When a transformation is explicitly allowed, prove separately that it preserves the required conditions and retain both names.
- **Historical attribution.** Identify inspectable source files, versions, times and dependencies. Identical code can establish a textual relationship. Differences in code alone cannot establish independent discovery either.

To claim that a source actually does work in an argument, restrict the argument to explicit premises and ask whether the step remains derivable within the **same class of permitted derivations or records** after its removal. See [T1](01-warrant.md). Admitting arbitrary mathematical truths as background would dissolve many questions of dependence. The test bears on replaceability relative to specified records. Asking what a researcher actually relied on in believing a conclusion requires additional causal and temporal evidence about belief formation.

**Reverse limitations.** Failure of existing counterexamples to work across readings does not establish the absence of a common counterexample. When a replacement construction secures generality, that generality cannot retrospectively be attributed to the earlier supplement. The two errors lie on opposite sides of the quantifier shift.

## 5 What experience would call for revising the norm?

If a catalogue explicitly specifies a default reading and professional readers consistently proceed only on that reading, there is no reason to impose responsibility for unpromised substitutions. If a speech community consistently understands “provide that proof” as any proof of its conclusion, more explicit wording must trigger the third commitment. If long version histories only lead readers into further mistaken inferences, displaying all records may be poor interface design. Accordingly, assess separately whether sufficient grounds are held behind the scenes, whether the summary limits its claims accurately and whether readers can act correctly on it. The last question requires empirical study.
