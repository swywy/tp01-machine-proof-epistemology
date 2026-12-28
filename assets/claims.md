---
id: TP01-CLAIMS
type: claim-map
language: en-GB
---

# Claims open to rechecking

Each entry separates grounds from scope. Declaration links point to saved Lean
output with line numbers starting at 1. Axiom reports support only the formal
component. See the corresponding discussions for normative claims, readings of
sources and thought experiments. Look up reference keys in the [bibliography](sources.md).

## TP01-K01 · Normative judgement

With the audience, objections and further action fixed and justified, unqualified handover of a step requires compatible grounds for every authorised use.

**Scope.** We need not consider every imaginable misreading. One may reject the premises of the argument. They are proposed for a particular commission, without identifying them with conditions on everyone’s knowledge.

**Argument**  [TP01-A2](../argument/answer.md) · [TP01-T1](../method/01-warrant.md) · [TP01-T9](../method/09-use.md)

**Sources**  `hardwig85` · `moran05` · `owens06` · `williamson02` · `weiner05` · `group23`

- [`TP01.uniform_iff`](../TP01/evidence/lean-axioms.txt) · 4.27.0 · lean-axioms, line 3
- [`TP01.opposed_no_uniform`](../TP01/evidence/lean-axioms.txt) · 4.27.0 · lean-axioms, line 4
- [`TP01.Decision.one`](../TP01/evidence/lean-axioms.txt) · 4.27.0 · lean-axioms, line 190

## TP01-K02 · Theoretical comparison

Reviewing specifications, distinguishing fidelity of statements from fidelity of proofs and splitting questions by reading all have clear precedents.

**Scope.** Our further question concerns object reuse and responsibility for selection when answers have the same sign. We claim no priority for detecting semantic mismatch.

**Argument**  [TP01-A1](../argument/dispute.md) · [TP01-A2](../argument/answer.md)

**Sources**  `pollack97` · `duede25` · `vall26` · `corr26` · `eigner26` · `autoip26` · `refuto26` · `poiroux25`

## TP01-K03 · Formal inference

Permission to select depends on whether a common deliverable option exists within the same visible record.

**Scope.** Allowing subsequent choice of proof, changes in background or new conventions requires respecifying the options.

**Argument**  [TP01-T9](../method/09-use.md) · [TP01-T10](../method/10-choice.md)

**Sources**  `ciardelli17` · `ciardelli16` · `inq18` · `fervari17`

**Records**  [menus-results.json](../TP01/verification/menus-results.json)

- [`TP01.Decision.one`](../TP01/evidence/lean-axioms.txt) · 4.27.0 · lean-axioms, line 190
- [`TP01.Decision.menu`](../TP01/evidence/lean-axioms.txt) · 4.27.0 · lean-axioms, line 191
- [`TP01.Menus.coarsest_iff`](../TP01/evidence/lean-axioms.txt) · 4.27.0 · lean-axioms, line 205

## TP01-K04 · Recheckable observation

Each PDF version contains nine relevant page–link pairs pointing to eight paths. The passage for 741(ii) links to 12(ii).

**Scope.** Path check against a pinned repository snapshot. Do not extrapolate to journal supplements, the main branch at arbitrary dates or authorial intent.

**Argument**  [TP01-C0](../cases/corpus.md)

**Sources**  `apnv1` · `apnv2` · `science26` · `toledo`

**Records**  [corpus.json](../TP01/evidence/corpus.json) · [publication.json](../TP01/evidence/publication.json)

## TP01-K05 · Interpretation of the original text

The original paragraph for 741(i) says only “density”. Both natural and upper density have interpretive support. Lower density is examined as a separately listed variant.

**Scope.** The three conventions have different historical weight. Usage in a neighbouring paragraph cannot uniquely determine what the author had in mind.

**Argument**  [TP01-C741](../cases/741.md)

**Sources**  `erdos94` · `apnv2`

**Records**  [publication.json](../TP01/evidence/publication.json)

## TP01-K06 · Public source replay

In the pinned APN commit, the final item for 741(i) negates the natural-density version.

**Scope.** This alone provides no direct warrant for an affirmative answer for upper density.

**Argument**  [TP01-C741](../cases/741.md) · [TP01-C0](../cases/corpus.md)

**Sources**  `apnv2` · `toledo`

- [`Erdos741.target_theorem_0`](../TP01/evidence/public/APN741N.txt) · 4.27.0 · APN741N, line 3543
- [`TP01.Replay.checkedN`](../TP01/evidence/public/APN741N.txt) · 4.27.0 · APN741N, line 3585

## TP01-K07 · Public source replay

A separately checked Formal Conjectures declaration confirms an affirmative answer for upper density.

**Scope.** Keep it separate from other placeholder declarations in that file. This certificate leaves the final APN target unchanged.

**Argument**  [TP01-C741](../cases/741.md)

**Sources**  `apnv2`

- [`Erdos741.erdos_741.variants.upper`](../TP01/evidence/public/FC741U.txt) · 4.27.0 · FC741U, line 133
- [`TP01.Replay.checkedU`](../TP01/evidence/public/FC741U.txt) · 4.27.0 · FC741U, line 136
- [`TP01.Replay.checkedU`](../TP01/evidence/public/FC741UOnly.txt) · 4.27.0 · FC741UOnly, line 127

## TP01-K08 · Provenance

Pauzner’s original file and the Left to Solve port share substantial structure. ProofXiv points to the latter.

**Scope.** Three displays cannot be added up as three independent proofs. Textual comparison does not guarantee equality of all transitive dependencies.

**Argument**  [TP01-C741-L](../cases/741-lower.md) · [TP01-C741-R](../cases/741-separation.md)

**Records**  [741-lineage.json](../TP01/evidence/741-lineage.json) · [741-records.json](../TP01/evidence/741-records.json) · [pins.json](../TP01/evidence/native741/pins.json)

- [`TP01.Compared.equal_objects`](../TP01/evidence/741-alignment427.txt) · 4.27.0 · 741-alignment427, line 2

## TP01-K09 · Port of public source

Pauzner’s lower-density counterexample gives a negative answer.

**Scope.** This row concerns a compatibility replay in the 4.27 environment. The native build is listed separately and needs its own verification.

**Argument**  [TP01-C741-L](../cases/741-lower.md)

- [`Erdos741.erdos_741.variants.lower`](../TP01/evidence/public/Pauzner741L.txt) · 4.27.0 · Pauzner741L, line 227
- [`TP01.Replay.checkedL741`](../TP01/evidence/public/Pauzner741L.txt) · 4.27.0 · Pauzner741L, line 230

## TP01-K10 · Derivation in this study

Fix the original set A₀. The lower density of A₀+A₀ is exactly 1/8 and its upper density is 1. Finite additions or arbitrary uniformly bounded one-sided perturbations cannot remove arbitrarily long gaps.

**Scope.** This leaves intact the positive lower-density condition that the original already satisfies.

**Argument**  [TP01-C741-R](../cases/741-separation.md) · [TP01-C741-L](../cases/741-lower.md)

- [`TP01.Original.exact_lower`](../TP01/evidence/741-objects.txt) · 4.27.0 · 741-objects, line 298
- [`TP01.Original.exact_upper`](../TP01/evidence/741-objects.txt) · 4.27.0 · 741-objects, line 300
- [`TP01.Original.no_density`](../TP01/evidence/741-objects.txt) · 4.27.0 · 741-objects, line 302
- [`TP01.Original.unbounded_gaps`](../TP01/evidence/741-objects.txt) · 4.27.0 · 741-objects, line 239
- [`TP01.Original.robust`](../TP01/evidence/741-objects.txt) · 4.27.0 · 741-objects, line 247
- [`TP01.Original.X_far`](../TP01/evidence/741-objects.txt) · 4.27.0 · 741-objects, line 306

## TP01-K11 · Derivation in this study

Define X separately. X+X comprises all natural numbers and for any two disjoint subsets of X at least one self-sumset has lower density zero.

**Scope.** Proved by changing the object in an earlier method of construction. Neither a direct inference from positive lower density nor a claim of worldwide priority.

**Argument**  [TP01-C741-X](../cases/741-exact.md) · [TP01-C741-R](../cases/741-separation.md)

**Sources**  `nath16` · `bloom`

**Records**  [FCAPI.lean](../TP01/replay/FCAPI.lean)

- [`TP01.Interfaces.X`](../TP01/evidence/extensions.txt) · 4.27.0 · extensions, line 1219
- [`TP01.Interfaces.X_selfsum`](../TP01/evidence/extensions.txt) · 4.27.0 · extensions, line 1221
- [`TP01.Interfaces.X_forces_zero`](../TP01/evidence/extensions.txt) · 4.27.0 · extensions, line 1224
- [`TP01.Interfaces.X_partition`](../TP01/evidence/extensions.txt) · 4.27.0 · extensions, line 1227
- [`TP01.Interfaces.X_oscillates`](../TP01/evidence/extensions.txt) · 4.27.0 · extensions, line 1229

## TP01-K12 · Derivation in this study

For complete additive bases of order two, the three obstructions N, L and G realise exactly five rows, characterised by L implying both N and G.

**Scope.** N, L and G denote partition obstructions. For the universal question of 741(i) check the ambient-set premise separately.

**Argument**  [TP01-C741-FIVE](../cases/741-five.md) · [TP01-C741-X](../cases/741-exact.md) · [TP01-C741-B](../cases/741-basis.md)

**Sources**  `apssv26` · `apnv2`

- [`TP01.Witness.five_FC`](../TP01/evidence/extensions.txt) · 4.27.0 · extensions, line 1288
- [`TP01.Witness.roleS`](../TP01/evidence/extensions.txt) · 4.27.0 · extensions, line 1277
- [`TP01.Witness.roleX`](../TP01/evidence/extensions.txt) · 4.27.0 · extensions, line 350
- [`TP01.Witness.roleB`](../TP01/evidence/extensions.txt) · 4.27.0 · extensions, line 349
- [`TP01.Witness.roleZ`](../TP01/evidence/extensions.txt) · 4.27.0 · extensions, line 348
- [`TP01.Witness.role0`](../TP01/evidence/extensions.txt) · 4.27.0 · extensions, line 355

## TP01-K13 · Derivation in this study

The existence proofs using Z and X are definitionally equal in Lean. The original witnesses have opposite values for use N.

**Scope.** Restricted to ordinary functions receiving only the proof value. Source, filenames, syntax or enquiries to a custodian change the input.

**Argument**  [TP01-T11](../method/11-lean.md) · [TP01-C741-FIVE](../cases/741-five.md)

**Sources**  `pollack97` · `verbeek16`

- [`TP01.Witness.checked_equality`](../TP01/evidence/extensions.txt) · 4.27.0 · extensions, line 382
- [`TP01.Witness.records_differ`](../TP01/evidence/extensions.txt) · 4.27.0 · extensions, line 384
- [`TP01.Witness.no_N`](../TP01/evidence/extensions.txt) · 4.27.0 · extensions, line 388
- [`TP01.Witness.keeping_data`](../TP01/evidence/extensions.txt) · 4.27.0 · extensions, line 389
- [`TP01.Erasure.accessible_iff`](../TP01/evidence/lean-axioms.txt) · 4.27.0 · lean-axioms, line 211

## TP01-K14 · Derivation in this study

In Problem 125 the ambient set admitting both zeroth powers has lower density zero. The negative answer transfers to any fixed positive starting exponent.

**Scope.** Mere absence of positive natural density lacks that general transfer property. The upper-density question of the original problem is left open here.

**Argument**  [TP01-C125](../cases/125.md)

**Sources**  `burr96` · `apnv2`

- [`TP01.Replay.zeroL`](../TP01/evidence/public/APN125L.txt) · 4.27.0 · APN125L, line 1335
- [`TP01.Interfaces.lower_125`](../TP01/evidence/extensions.txt) · 4.27.0 · extensions, line 1263
- [`TP01.Interfaces.natural_125`](../TP01/evidence/extensions.txt) · 4.27.0 · extensions, line 1265
- [`TP01.Interfaces.transfer_125`](../TP01/evidence/extensions.txt) · 4.27.0 · extensions, line 1272

## TP01-K15 · Derivation in this study

Thinning to a proper subset transfers the existence conclusion of Problem 12(ii) to (i).

**Scope.** Lean’s default for the real-valued liminf prevents direct use of the fast-growing original. Moving to the extended reals requires separate explanation.

**Argument**  [TP01-C12](../cases/12.md) · [TP01-T14](../method/14-transfer.md) · [TP01-T22](../method/22-readings.md)

**Sources**  `erdos70` · `erdos75` · `apnv2`

- [`TP01.Replay.checked12B`](../TP01/evidence/public/APN12B.txt) · 4.27.0 · APN12B, line 1373
- [`TP01.Replay.changed12`](../TP01/evidence/public/APN12B.txt) · 4.27.0 · APN12B, line 1378
- [`TP01.Replay.from12B`](../TP01/evidence/public/APN12B.txt) · 4.27.0 · APN12B, line 1390

## TP01-K16 · Derivation in this study

The real lower limit of the normalised count in Problem 12(i) is 1 for the reconstructed textual set and 1/2 for the attachment’s MyGoodSet. The bound 1/√2 in the text cannot be assigned to the attachment’s original example.

**Scope.** Readers must separately check the correspondence from text to reconstructed formal definition. We do not assume the attachment promises that constant.

**Argument**  [TP01-C12](../cases/12.md) · [TP01-T26](../method/26-named.md) · [TP01-T29](../method/29-two.md)

**Sources**  `apnv2` · `hexagon12`

- [`TP01.PairedA.by_text`](../TP01/evidence/printed.txt) · 4.27.0 · printed, line 99
- [`TP01.PairedA.by_release`](../TP01/evidence/printed.txt) · 4.27.0 · printed, line 100
- [`TP01.PairedA.different`](../TP01/evidence/printed.txt) · 4.27.0 · printed, line 103
- [`TP01.PairedA.robust`](../TP01/evidence/printed.txt) · 4.27.0 · printed, line 104

## TP01-K17 · Derivation in this study

Parameter choices in Problem 12(ii) can move the numerical strength of one textual approach across the attachment’s threshold.

**Scope.** Compares specified nominal parameters and permissible choices. It supplies no unconditional ordering of all proofs.

**Argument**  [TP01-C12](../cases/12.md) · [TP01-T27](../method/27-choices.md) · [TP01-T28](../method/28-prefix.md) · [TP01-T30](../method/30-spheres.md)

**Sources**  `apnv2`

**Records**  [sphere-example.json](../TP01/evidence/sphere-example.json)

- [`TP01.Sphere.separates`](../TP01/evidence/sphere.txt) · 4.27.0 · sphere, line 119
- [`TP01.Sphere.bracketed`](../TP01/evidence/sphere.txt) · 4.27.0 · sphere, line 120
- [`TP01.Sphere.no_rank`](../TP01/evidence/sphere.txt) · 4.27.0 · sphere, line 121

## TP01-K18 · Failure and repair

The registry entry for Problem 26 has a placeholder. The April file linked externally failed to compile unchanged in its pinned project. A separate version passed with Classical opened locally.

**Scope.** Separate the original attempt, repair, May version and cross-project diagnostic. They cannot count as one success.

**Argument**  [TP01-C26](../cases/26.md) · [TP01-T32](../method/32-literal.md)

**Sources**  `erdos95`

**Records**  [26-registry.json](../TP01/evidence/26-registry.json) · [26-native-diagnostic.json](../TP01/evidence/26-native-diagnostic.json) · [26-controls.json](../TP01/evidence/26-controls.json)

- [`TP01.Text26.april_distinct`](../TP01/evidence/literal-april.txt) · 4.27.0 · literal-april, line 389
- [`TP01.Text26.read_target`](../TP01/evidence/literal-april.txt) · 4.27.0 · literal-april, line 426
- [`TP01.Text26.release_distinct`](../TP01/evidence/literal-apn.txt) · 4.27.0 · literal-apn, line 37

## TP01-K19 · Derivation in this study

The difference between nonzero shifts and shifts including zero in Problem 26 is realisable.

**Scope.** Judge the final declaration, further implications of the file and identity of the textual and original objects separately.

**Argument**  [TP01-C26](../cases/26.md) · [TP01-T31](../method/31-shifts.md)

**Sources**  `erdos95` · `apnv2`

- [`TP01.Shift.positive_and_zero`](../TP01/evidence/shifts.txt) · 4.27.0 · shifts, line 2351
- [`TP01.Shift.aug_zero`](../TP01/evidence/shifts.txt) · 4.27.0 · shifts, line 2327
- [`TP01.Shift.strong`](../TP01/evidence/shifts.txt) · 4.27.0 · shifts, line 2301
- [`TP01.Replay.sharper26`](../TP01/evidence/public/APN26T.txt) · 4.27.0 · APN26T, line 2837

## TP01-K20 · Conditional theorem

Z, S and X give an actual table for N, G and P in which each pair shares an item but all three have none in common.

**Scope.** The model fixes one fault at an unknown location during rechecking, the number of sources and the extent of honesty. P denotes existence of a good partition for positive lower density.

**Argument**  [TP01-T33](../method/33-retest.md) · [TP01-C741-FIVE](../cases/741-five.md)

**Sources**  `group23` · `damf24`

**Records**  [retests-results.json](../TP01/verification/retests-results.json)

- [`TP01.Review741.table`](../TP01/evidence/review.txt) · 4.27.0 · review, line 27
- [`TP01.Review741.pairs`](../TP01/evidence/review.txt) · 4.27.0 · review, line 29
- [`TP01.Review741.collective`](../TP01/evidence/review.txt) · 4.27.0 · review, line 30
- [`TP01.Review741.answer_one`](../TP01/evidence/review.txt) · 4.27.0 · review, line 32
- [`TP01.Review741.identify`](../TP01/evidence/review.txt) · 4.27.0 · review, line 33

## TP01-K21 · Conditional theorem

For n existing sources, arbitrary binary follow-ups and t true items required, fixed arrangements have threshold n+b≤(n−t)2^b. Adaptive arrangements have threshold n+1≤(n−t)2^b.

**Scope.** Assume n at least 3 and 1≤t<n. Counts concern supplementary binary answers alone. See the written proofs for original columns and additional sources.

**Argument**  [TP01-T34](../method/34-frontier.md) · [TP01-T33](../method/33-retest.md)

**Sources**  `hamming50` · `wildon16` · `ellis08`

**Records**  [frontier-results.json](../TP01/verification/frontier-results.json)

- [`TP01.Consult.exact_cost`](../TP01/evidence/consult.txt) · 4.27.0 · consult, line 34
- [`TP01.Consult.adaptive_cost`](../TP01/evidence/consult.txt) · 4.27.0 · consult, line 55
- [`TP01.Consult.named`](../TP01/evidence/consult.txt) · 4.27.0 · consult, line 53

## TP01-K22 · Conditional theorem

A custodian selects true entries. Under permutation symmetry the joint condition on candidate limits at first issue and after withdrawal is P≤r·|M_k|.

**Scope.** Does not cover arbitrary asymmetric historical relations or circumstances in which the entries themselves are also untrustworthy.

**Argument**  [TP01-T35](../method/35-disclosure.md)

**Sources**  `hall35` · `simon24` · `kirk19`

**Records**  [disclosure-results.json](../TP01/verification/disclosure-results.json)

- [`TP01.Disclose.code_iff`](../TP01/evidence/disclosure.txt) · 4.27.0 · disclosure, line 8
- [`TP01.Disclose.plan_iff`](../TP01/evidence/disclosure.txt) · 4.27.0 · disclosure, line 13
- [`TP01.Disclose.neutral`](../TP01/evidence/disclosure.txt) · 4.27.0 · disclosure, line 26
- [`TP01.Disclose.threshold`](../TP01/evidence/disclosure.txt) · 4.27.0 · disclosure, line 27

## TP01-K23 · Derivation in this study

By agreement, one true N entry from the five examples and its selected index suffice to recover any of ten tables. No single-entry protocol guarantees decodability when further true material is added without a mark identifying the initial selection.

**Scope.** The hypothetical custodian carries no responsibility for actual institutions. Additional truths and simultaneous erasure of the mark are two changes.

**Argument**  [TP01-T35](../method/35-disclosure.md) · [TP01-C741-FIVE](../cases/741-five.md)

**Sources**  `kirk19`

**Records**  [disclosure-results.json](../TP01/verification/disclosure-results.json)

- [`TP01.OneCell.possible`](../TP01/evidence/disclosure741.txt) · 4.27.0 · disclosure741, line 6
- [`TP01.OneCell.clash`](../TP01/evidence/disclosure741.txt) · 4.27.0 · disclosure741, line 8
- [`TP01.OneCell.unstable`](../TP01/evidence/disclosure741.txt) · 4.27.0 · disclosure741, line 9
- [`TP01.OneCell.realize`](../TP01/evidence/disclosure741.txt) · 4.27.0 · disclosure741, line 32
- [`TP01.OneCell.onlyRows`](../TP01/evidence/disclosure741.txt) · 4.27.0 · disclosure741, line 33
- [`TP01.OneCell.checkable`](../TP01/evidence/disclosure741.txt) · 4.27.0 · disclosure741, line 34

## TP01-K24 · Untested conjecture

Displaying the same facts in three aligned columns may improve joint acceptance of the conclusion and rejection of a false attribution.

**Scope.** Prospective power only. No observations of humans, registration or recruitment.

**Argument**  [TP01-E1](../argument/experiment.md)

**Sources**  `liao20` · `newcombe98`

**Records**  [stimuli.json](../TP01/argument/stimuli.json) · [design-results.json](../TP01/verification/design-results.json)

## TP01-K25 · General criterion

If both parties must enter the same item on their respective observations, each component linked by indistinguishability to either party needs a common available option.

**Scope.** Applies to the given situations, fixed permissions and rules that can be agreed in advance. Choice in infinite spaces may be uncomputable.

**Argument**  [TP01-T36](../method/36-joint.md) · [TP01-A2](../argument/answer.md) · [TP01-A1](../argument/dispute.md)

**Sources**  `gk73` · `hm90` · `moses16` · `group23`

- [`TP01.Joint.agreement`](../TP01/evidence/joint741.txt) · 4.27.0 · joint741, line 5
- [`TP01.Joint.colouring`](../TP01/evidence/joint741.txt) · 4.27.0 · joint741, line 6
- [`TP01.Joint.sender`](../TP01/evidence/joint741.txt) · 4.27.0 · joint741, line 8

## TP01-K26 · Counterexample and repair

Both lists draw from B⁺ and X and the institution knows they intersect. One-way messages can still fail to secure joint identification. One bit broadcast by an editor pooling both lists or one bit sent by each party suffices.

**Scope.** The list permissions and communication conditions are hypothetical. The bases’ properties and success or failure of the protocols have formal proofs.

**Argument**  [TP01-T36](../method/36-joint.md) · [TP01-C741-FIVE](../cases/741-five.md) · [TP01-A2](../argument/answer.md)

**Sources**  `hm90` · `group23`

**Records**  [exchange-results.json](../TP01/verification/exchange-results.json)

- [`TP01.Shared.facts`](../TP01/evidence/joint741.txt) · 4.27.0 · joint741, line 29
- [`TP01.Shared.different`](../TP01/evidence/joint741.txt) · 4.27.0 · joint741, line 30
- [`TP01.Shared.local_use`](../TP01/evidence/joint741.txt) · 4.27.0 · joint741, line 31
- [`TP01.Shared.pooled`](../TP01/evidence/joint741.txt) · 4.27.0 · joint741, line 33
- [`TP01.Shared.no_left_msg`](../TP01/evidence/joint741.txt) · 4.27.0 · joint741, line 39
- [`TP01.Shared.no_right_msg`](../TP01/evidence/joint741.txt) · 4.27.0 · joint741, line 40
- [`TP01.Shared.editor`](../TP01/evidence/joint741.txt) · 4.27.0 · joint741, line 41
- [`TP01.Shared.exchange`](../TP01/evidence/joint741.txt) · 4.27.0 · joint741, line 42

## TP01-K27 · Communication lower bound

For simultaneous symbols, arbitrary intersecting lists and identical authorised outputs at each end, p+q is at least 2^k and 2^(k−1) symbols per side suffice.

**Scope.** p and q count distinguishable symbols. They do not directly measure expected communication length or actual review cost.

**Argument**  [TP01-T37](../method/37-exchange.md) · [TP01-T36](../method/36-joint.md)

**Sources**  `gav20` · `gk73`

**Records**  [menu-certificates.json](../TP01/verification/menu-certificates.json)

- [`TP01.Exchange.nested`](../TP01/evidence/joint.txt) · 4.27.0 · joint, line 3
- [`TP01.Exchange.collision`](../TP01/evidence/joint.txt) · 4.27.0 · joint, line 4
- [`TP01.Exchange.total`](../TP01/evidence/joint.txt) · 4.27.0 · joint, line 8
- [`TP01.Exchange.omitted`](../TP01/evidence/joint.txt) · 4.27.0 · joint, line 9
- [`TP01.Exchange.symbols`](../TP01/evidence/joint.txt) · 4.27.0 · joint, line 10

## TP01-K28 · Sharp bounds for five objects

For simultaneous delivery with five reusable objects, at most 10 or 11 symbols for Alice require at least 27 or 23 respectively for Bob. Both bounds are attained.

**Scope.** Covers arbitrary intersecting pairs of eligible lists. Lean checks the strengthened lower bounds. A separate program verifies unbalanced schemes.

**Argument**  [TP01-T37](../method/37-exchange.md) · [TP01-C741-FIVE](../cases/741-five.md)

**Sources**  `gav20`

**Records**  [exchange-results.json](../TP01/verification/exchange-results.json) · [menu-certificates.json](../TP01/verification/menu-certificates.json)

- [`TP01.Exchange.Five.pair_end`](../TP01/evidence/joint.txt) · 4.27.0 · joint, line 20
- [`TP01.Exchange.Five.triple_singleton`](../TP01/evidence/joint.txt) · 4.27.0 · joint, line 21
- [`TP01.Exchange.Five.bound_ten`](../TP01/evidence/joint.txt) · 4.27.0 · joint, line 37
- [`TP01.Exchange.Five.bound_eleven`](../TP01/evidence/joint.txt) · 4.27.0 · joint, line 38

## TP01-K29 · Original and port

Each pinned source derives a negation for lower density in 4.33.1. A separate check finds a placeholder in the identically named positive statement of the registry used by the port.

**Scope.** Merging a PR, static registration and independent discovery are distinct. The registry is a positive control, excluded from successful targets.

**Argument**  [TP01-C741-P](../cases/741-provenance.md) · [TP01-C741](../cases/741.md)

**Sources**  `erdos94` · `leanax`

**Records**  [741-records.json](../TP01/evidence/741-records.json) · [pins.json](../TP01/evidence/native741/pins.json) · [741-lineage.json](../TP01/evidence/741-lineage.json)

- [`Erdos741.erdos_741.variants.lower`](../TP01/evidence/native741/origin.txt) · 4.33.1 · origin, line 8
- [`TP01.Native.verified`](../TP01/evidence/native741/origin.txt) · 4.33.1 · origin, line 17
- [`OMA.disproof`](../TP01/evidence/native741/port.txt) · 4.33.1 · port, line 8
- [`TP01.Native.verified`](../TP01/evidence/native741/port.txt) · 4.33.1 · port, line 21
- [`Erdos741.erdos_741.variants.lower`](../TP01/evidence/native741/port.txt) · placeholder control · port, line 27

## TP01-K30 · Objects in a shared environment

Putting the other side’s 31 definitions under the same imports allows both sides to check equality of the original sets. Each environment also checks exact lower density 1/8, upper density 1 and the obstruction to bounded movement.

**Scope.** Equality holds within a shared interpretation environment and cannot establish identity of full reference graphs or generation histories.

**Argument**  [TP01-C741-P](../cases/741-provenance.md) · [TP01-C741-R](../cases/741-separation.md)

**Records**  [origin.json](../TP01/evidence/native741/trace/origin.json) · [port.json](../TP01/evidence/native741/trace/port.json)

- [`TP01.Compared.equal_objects`](../TP01/evidence/native741/origin-alignment.txt) · 4.33.1 · origin-alignment, line 5
- [`TP01.Compared.equal_objects`](../TP01/evidence/native741/port-alignment.txt) · 4.33.1 · port-alignment, line 5
- [`TP01.Original.exact_lower`](../TP01/evidence/native741/origin-analysis.txt) · 4.33.1 · origin-analysis, line 54
- [`TP01.Original.exact_upper`](../TP01/evidence/native741/origin-analysis.txt) · 4.33.1 · origin-analysis, line 56
- [`TP01.Original.robust`](../TP01/evidence/native741/origin-analysis.txt) · 4.33.1 · origin-analysis, line 16
- [`TP01.Original.no_density`](../TP01/evidence/native741/port-analysis.txt) · 4.33.1 · port-analysis, line 58
- [`TP01.Original.unbounded_gaps`](../TP01/evidence/native741/port-analysis.txt) · 4.33.1 · port-analysis, line 10

## TP01-K31 · A joint declaration about distinct objects

Both A₀ and X prevent the two colour self-sumsets from having positive lower density together. The self-sumset of A₀ has no natural density while that of X covers all natural numbers. Members of X lie arbitrarily far from A₀.

**Scope.** Within each import regime one named declaration gives the results side by side. No assumption of identical choices across Lean versions.

**Argument**  [TP01-C741-P](../cases/741-provenance.md) · [TP01-C741-R](../cases/741-separation.md) · [TP01-C741-X](../cases/741-exact.md)

**Sources**  `bloom`

**Records**  [support.json](../TP01/evidence/native741/paired/support.json) · [Pair741.leaninc](../TP01/replay/targets/Pair741.leaninc)

- [`TP01.Pair741.named_separation`](../TP01/evidence/native741/paired/origin.txt) · 4.33.1 · origin, line 118
- [`TP01.Pair741.origin_blocks`](../TP01/evidence/native741/paired/origin.txt) · 4.33.1 · origin, line 105
- [`TP01.Pair741.X_blocks`](../TP01/evidence/native741/paired/origin.txt) · 4.33.1 · origin, line 107
- [`TP01.Pair741.named_separation`](../TP01/evidence/native741/paired/port.txt) · 4.33.1 · port, line 118
- [`TP01.Interfaces.X_selfsum`](../TP01/evidence/native741/paired/port.txt) · 4.33.1 · port, line 5
- [`TP01.Interfaces.X_forces_zero`](../TP01/evidence/native741/paired/port.txt) · 4.33.1 · port, line 8
- [`TP01.Interfaces.X_partition`](../TP01/evidence/native741/paired/port.txt) · 4.33.1 · port, line 11
- [`TP01.Original.X_far`](../TP01/evidence/native741/paired/port.txt) · 4.33.1 · port, line 97

## TP01-K32 · Type and premise

Remove the registry module and use the same positive statement as the type of a local variable. On leaving the local context a premise-free negation can still be given directly. Changing to upper density defeats the original proof body. A different affirmative proof passes.

**Scope.** A single compilation error by itself cannot rule out mathematical possibility. The affirmative upper-density result has separate support. Modified files are reported as controls.

**Argument**  [TP01-T38](../method/38-intervention.md) · [TP01-C741-P](../cases/741-provenance.md)

**Sources**  `alama12` · `leanmods`

**Records**  [switched.txt](../TP01/evidence/native741/control/switched.txt) · [upper.json](../TP01/evidence/native741/control/upper.json)

- [`OMA.disproof`](../TP01/evidence/native741/control/port-module.txt) · 4.33.1 · port-module, line 5
- [`TP01.Scoped.direct`](../TP01/evidence/native741/control/port-module.txt) · 4.33.1 · port-module, line 10
- [`OMA.switched`](../TP01/evidence/native741/control/matching.txt) · 4.33.1 · matching, line 1
- [`TP01.Upper.solved`](../TP01/evidence/native741/control/upper.txt) · 4.33.1 · upper, line 63

## TP01-K33 · Import intervention

Keeping the mathematical text, project and original set fixed and changing only import to import all for the integer order module reproduces the first-layer graph difference between the originals.

**Scope.** Compares local tables of referenced names and the first boundary into imports. No inference of identity of all expressions, technical environments or author contributions.

**Argument**  [TP01-T38](../method/38-intervention.md) · [TP01-C741-P](../cases/741-provenance.md)

**Sources**  `alama12` · `leanmods` · `leanax`

**Records**  [summary.json](../TP01/evidence/native741/control/summary.json) · [intervene741.py](../TP01/replay/intervene741.py)

- [`OMA.disproof`](../TP01/evidence/native741/control/port-regular.txt) · 4.33.1 · port-regular, line 7
- [`TP01.Scoped.direct`](../TP01/evidence/native741/control/port-regular.txt) · 4.33.1 · port-regular, line 12
- [`OMA.disproof`](../TP01/evidence/native741/control/port-all.txt) · 4.33.1 · port-all, line 7
- [`TP01.Scoped.direct`](../TP01/evidence/native741/control/port-all.txt) · 4.33.1 · port-all, line 12
- [`TP01.Compared.equal_objects`](../TP01/evidence/native741/control/object-port-regular.txt) · 4.33.1 · object-port-regular, line 2
- [`TP01.Compared.equal_objects`](../TP01/evidence/native741/control/object-port-all.txt) · 4.33.1 · object-port-all, line 2

## TP01-K34 · Converse test

Reverse the order of a strict-inclusion question on the same two checked objects. All 7,345 reachable declarations and 134,904 categorised edges match individually. The relation holds in only one direction.

**Scope.** Newly designed control files. Both equivalence theorems are true. Names are recorded as sets separately for types, values and constructors, omitting argument order. Ordered expressions distinguish the cases.

**Argument**  [TP01-T39](../method/39-order.md) · [TP01-T38](../method/38-intervention.md) · [TP01-C741-P](../cases/741-provenance.md)

**Sources**  `tw24` · `g2t24`

**Records**  [forward.json](../TP01/evidence/native741/order/forward.json) · [reverse.json](../TP01/evidence/native741/order/reverse.json) · [order741.py](../TP01/replay/order741.py)

- [`TP01.Citation.strict`](../TP01/evidence/native741/order/base.txt) · 4.33.1 · base, line 1
- [`TP01.Citation.reversed`](../TP01/evidence/native741/order/base.txt) · 4.33.1 · base, line 2
- [`TP01.Citation.comparison`](../TP01/evidence/native741/order/base.txt) · 4.33.1 · base, line 3
- [`TP01.Citation.no_readout`](../TP01/evidence/native741/order/base.txt) · 4.33.1 · base, line 4
- [`TP01.Citation.answer`](../TP01/evidence/native741/order/forward.txt) · 4.33.1 · forward, line 3
- [`TP01.Citation.answer`](../TP01/evidence/native741/order/reverse.txt) · 4.33.1 · reverse, line 3

## TP01-K35 · Reference and authority

Interchanging object selection with local name lookup while preserving feasibility for all authorised lists requires exactly designation of every fixed object and constancy of successful co-reference outcomes between situations indistinguishable to either office.

**Scope.** Compares all lists. With only pointwise refinements of existing lists permitted, use inclusion of outcome tables. Existence of a mathematical rule leaves open whether those involved know how to apply it.

**Argument**  [TP01-T40](../method/40-naming.md) · [TP01-T36](../method/36-joint.md) · [TP01-C741-P](../cases/741-provenance.md) · [TP01-A2](../argument/answer.md)

**Sources**  `names18` · `nzt26` · `gk73`

**Records**  [Naming.lean](../TP01/verification/Naming.lean) · [naming.json](../TP01/evidence/naming.json)

- [`TP01.Naming.refinements`](../TP01/evidence/naming.txt) · 4.27.0 · naming, line 2
- [`TP01.Naming.forward`](../TP01/evidence/naming.txt) · 4.27.0 · naming, line 6
- [`TP01.Naming.reverse`](../TP01/evidence/naming.txt) · 4.27.0 · naming, line 7
- [`TP01.Naming.replacement`](../TP01/evidence/naming.txt) · 4.27.0 · naming, line 8
- [`TP01.Naming.no_alias_iff`](../TP01/evidence/naming.txt) · 4.27.0 · naming, line 10

## TP01-K36 · Executable counterexample

With B⁺ and X, failure can be arranged in each direction separately. A variable alias retained at just one office can also leave the feasibility of both commissions entirely unaffected.

**Scope.** Referents and their N, G and L properties are imported directly. Menus, lookups and authorisation arrangements are thought experiments. Exhaustive frequencies supply no practical failure rates.

**Argument**  [TP01-T40](../method/40-naming.md) · [TP01-T36](../method/36-joint.md) · [TP01-C741-P](../cases/741-provenance.md) · [TP01-A2](../argument/answer.md)

**Sources**  `perm16` · `partial16` · `names18`

**Records**  [Commands741.lean](../TP01/replay/Commands741.lean) · [naming-examples.json](../TP01/evidence/naming-examples.json) · [naming_examples.py](../TP01/verification/naming_examples.py)

- [`TP01.Commands.distinguish`](../TP01/evidence/naming.txt) · 4.27.0 · naming, line 34
- [`TP01.Commands.full_menu`](../TP01/evidence/naming.txt) · 4.27.0 · naming, line 36
- [`TP01.Commands.same_object`](../TP01/evidence/naming.txt) · 4.27.0 · naming, line 38
- [`TP01.Commands.no_slots`](../TP01/evidence/naming.txt) · 4.27.0 · naming, line 39
- [`TP01.Commands.hint`](../TP01/evidence/naming.txt) · 4.27.0 · naming, line 40
- [`TP01.Commands.stable_names`](../TP01/evidence/naming.txt) · 4.27.0 · naming, line 41
- [`TP01.Commands.use_current`](../TP01/evidence/naming.txt) · 4.27.0 · naming, line 42
- [`TP01.Commands.cannot_select`](../TP01/evidence/naming.txt) · 4.27.0 · naming, line 43
- [`TP01.Commands.one_alias_enough_to_keep`](../TP01/evidence/naming.txt) · 4.27.0 · naming, line 45
