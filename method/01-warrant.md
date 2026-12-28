---
id: TP01-T1
type: argument-and-theorem
status: "The normative premise is contestable. The conditional inferences have Lean proofs."
subject: "From a checked formula to a revisable public answer"
keywords: [epistemology of mathematics, testimony, dependence, fallibilism, hitting set, common failure]
---

# From a checked formula to a revisable public answer

## 1 Which statement must one answer for?

The objects here are a historical question, a body of versioned materials and a response addressed to a particular readership. Five judgements are involved.

| Judgement | Minimum account required | What it does not establish alone |
|---|---|---|
| A formal statement has a proof | Explicit statement, dependencies, environment, permitted axioms and check result | Which original problem it expresses |
| A reading has an answer | A specific bridge from the formal result to that reading, its direction, quantifiers and nonemptiness | That this is the only reasonable reading |
| Several readings admit a common answer | A specified scope and support for the same answer sign on every reading | Synonymy or identity of grounds |
| This evidence bears the weight of the conclusion | Dependencies, alternative routes and what would change if it were removed | Independent discovery, priority or the psychological causes of conviction |
| Understanding the principle or reconstructing the original proof | A causal or structural account, correspondence of arguments and inferences the reader can perform | That acceptance by a proof checker alone guarantees understanding |

The normative premise is that **if** an unqualified public answer gives the intended readers reason to apply the same answer across a range of readings still at issue, the issuer should be able to answer for those substitutions. When a publisher has made a definition public and invites readers to use just that reading, the scope may be a singleton. An entry promising progress on each variant separately may fully discharge the commitment with separate answers. Reconstruction of an old proof requires the original steps to be traced as well. The title of a problem alone cannot determine the commitment.

In selecting readings, retain the wording, usage on the same page, editorial history, conventions of the problem library, relevant proofs and counterexamples, domain of objects and version promised to readers. Give reasons for including or excluding each reading. Where possible, fix the criteria before looking at answers. This study is retrospective. The answers were already known and there was **no** preregistration. Sensitivity analysis is therefore retained to make clear which conclusions vary with scope. A reading cannot be dropped because its answer is inconvenient. Nor must every logically conceivable misreading be included.

## 2 A finite model of the evidence record

Let $R$ be the nonempty set of readings admitted above, $W$ the candidate records and $B(w)$ independently accepted background conditions. The answer to reading r in a candidate record is $q_r(w)∈\{0,1\}$. Records can also contain hidden fields such as version identity, which definition is used and which proof corresponds to which statement. Further evidence can rule out a candidate. Different records may assign different truth values to a fixed mathematical sentence to represent answers that reasoning to date has left open. This implies neither variation of mathematical truth across possible worlds nor a real mathematical structure corresponding to every record.

Let $S$ be the reports under consideration. A report $e∈S$ supplies a constraint $A_e(w)$ and lists the failure domains $D_e⊆D$ on which it depends. Sources may include individuals, a common index, a shared definition, hardware, a checking implementation, a known mapping or the same manual derivation. The set $F⊆D$ specifies which assurances are withdrawn in this counterfactual review. For $D_e∩F=∅$ the report still requires its assertion to hold. Otherwise the constraint is suspended. A report losing its standing need not be false. A report with no dependencies is always effective. State explicitly what trust has entered the background.

Write $Γ$ for the permitted failure scenarios. Policies $\Gamma_k$ can grow by inclusion with strength $k$. A common example is $|F|≤k$. Permitting an unqualified answer across all listed scenarios is a robustness norm. It supplies no estimate of error probability.

$$
\operatorname{Live}_S(w,F;Γ)
\Longleftrightarrow B(w)\land F∈Γ\land
\forall e∈S\ (D_e∩F=∅\Rightarrow A_e(w)).
$$

A public assertion of $P$ is permitted when at least one pair is live and every live record satisfies $P$. **If no record is live, always report a conflict.** The norm keeps a determinate answer invariant under the declared failures. It rests on the robustness demanded by the commissioning party and cannot be derived from logic alone. If the actual record and failures fall within the background and policy and all unwithdrawn reports hold in the actual record, the permitted assertion holds there. With an unrecorded common error, robustness is relative to the evidence record alone.

## 3 Giving one answer and answering each question

Write $P_s(w)$ to mean that for all $r∈R$, $q_r(w)=s$. Fix the same nonempty set of readings and common evidence space. Public assertion of $P_s$ is permitted if and only if, for each r, public assertion of $q_r=s$ is permitted. Hence the following distinctions.

- A uniform answer requires $\exists s\,\forall r$ within a common scope of checking.
- Separate resolution requires only $\forall r\,\exists s_r$, allowing opposite $s_r$. Opposite answers established for different readings directly block a uniform answer.
- An omitted reading cannot be treated as true by default. Explicitly admit both possible answers or give external grounds for excluding the reading.

See uniform_iff and opposed_no_uniform in [Warrant.lean](../TP01/verification/Warrant.lean). If different readings matter only under different conditions, include those conditions as applicability flags and require a live witness for each relevant reading. This binary special case cannot simply be reused without the assumption that all readings apply.

## 4 Failure windows, alternative routes and repair

1. For $w$ to be live, $F$ must hit the dependency set of every report the record contradicts, with the background and policy also satisfied. This follows at once by taking the contrapositive report by report. If any contradicted report has no dependencies, even unrestricted withdrawal of sources cannot revive the record.
2. Under nested policies a record once live remains live. Let $\alpha$ be the first strength admitting any record and $\beta$ the first admitting a record against $P$. Use $∞$ for absence. Thus public assertion of $P$ is permitted exactly for $\alpha≤k<\beta$. When the policy counts failures without regard to their identities, compute the thresholds by finding the minimum hitting number of the dependency sets of contradicted reports, then minimising over the relevant records.
3. Withdraw a group of reports $G$, including any copies and dependent derivatives whose removal the question requires. Write $\gamma$ for the first strength then admitting a record against $P$. Removing constraints alone cannot eliminate a previously live record. Thus G is indispensable to the public assertion in the current dossier exactly for $\max(\alpha,\gamma)≤k<\beta$. Indispensability here is relative to the dossier, policy, question and declared scope of withdrawal.
4. Add reports with all other definitions, source domains and policy fixed. Repair succeeds if and only if at least one formerly live pair supporting $P$ still satisfies the new reports unaffected by failure and every formerly live pair opposing $P$ is excluded by at least one new report unaffected in that scenario. If the additions merely repeat or weaken existing constraints and use all their original dependencies, no repair results. See repair_iff and redundant_add.

**Three examples to check.** Abbreviate dependencies of each report by a string of letters.

- Three affirmative reports depend on ab, ac and bc respectively. Every pair overlaps, but any single failure leaves one report effective and any two suffice to disable all. The absence of two completely separate routes does not imply inability to tolerate a single failure. An omitted common dependency t of a, b and c would change the conclusion.
- Two affirmative reports depend solely on a and b respectively. At $k=0$ either can replace the other. At $k=1$ each is indispensable for a robust public assertion. At $k=2$ affirmation is no longer permitted. Indispensability can appear and then disappear.
- Two affirmative reports depend on a and bc respectively. One negative report depends on b. At $k=0$ there is a conflict. At $k=1$ withdrawing b leaves affirmation as the sole answer. At $k=2$ negation also becomes possible. This tests the substantive role of requiring consistency. Actual conflicts still call for investigation. One may not choose k arbitrarily to obtain a desired answer.

Run [audit.py](../TP01/verification/audit.py) and check the decision windows in [audit-results.json](../TP01/verification/audit-results.json). All six cases are synthetic models.

## 5 Three senses of dependence on evidence

Suppose the current $S$ is consistent. For each $(w,F)$ satisfying the background and policy but opposing $P$, define
$$
C(w,F)=\{e∈S: D_e∩F=∅,\ ¬A_e(w)\}.
$$
In contrast to §4, the elements here are **reports** rather than sources.

- A subdossier $K⊆S$ supports $P$ if and only if it hits every $C(w,F)$. Each opponent must face at least one effective refutation. Removing constraints preserves consistency. The inclusion-minimal supporting combinations are the minimal hitting sets of this family.
- A withdrawal $G$ defeats the original public assertion if and only if it contains some $C(w,F)$. Minimal withdrawals are exactly the minimal members of this family. If the assertion was never warranted, the smallest defeating group can be empty.
- Given a warranted assertion, $G$ is indispensable to it exactly when $G$ intersects every minimal support. An individual report appears in at least one minimal support exactly when it is indispensable in some subdossier. The first condition requires reaching every route. The second asks only whether the item can do work in one irredundant argument.

Three different claims correspond to these distinctions. Material may have contributed to actual discovery, functioned as an effective premise of an available argument or been indispensable for a robust public assertion in the present dossier as a whole. The first requires historical evidence. For formal conditions on the other two see support_iff, minimal_loss, group_iff and participates_iff in [Support.lean](../TP01/verification/Support.lean). None alone settles authorship.

## 6 Why track both versions and shared sources?

In a fixed model of withdrawal, failure of $F$ combined with deletion of $G$ is equivalent to deleting the following reports with no source failures.
$$
G∪\{e∈S:D_e∩F≠∅\}.
$$
Thus a complete table of behaviour under report deletions and a trustworthy incidence relation between reports and sources suffice to recover arbitrary joint operations. See compiled_deletion.

**Two summaries taken separately may nevertheless fail to combine.** Four reports affirm the same point. In the first dossier, reports 1 and 3 come from a and 2 and 4 from b. In the second, 1 and 4 come from a and 2 and 3 from b. For source withdrawal alone the behaviour is identical. Only failure of both a and b removes support. For named deletions alone the behaviour is also identical. Only deletion of all reports removes support. Counts per source likewise agree. Withdraw a while deleting 2 and 4. The first dossier has no evidence, while the second retains report 3 from b. Recording which source supplied each item has practical value for correction.

**Limits of the rule.** If loss of a report prompts someone else to recompute, turns evidence into counterevidence or changes candidate readings and background, the process falls outside monotone withdrawal as modelled here. Whether someone actually formed a belief on the basis of evidence requires information about use, causation and history. A table-deletion test establishes no psychological fact.
