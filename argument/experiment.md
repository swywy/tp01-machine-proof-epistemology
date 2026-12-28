---
id: TP01-E1
type: prospective-study
subject: "Does changing only the layout affect readers’ judgements about the scope of a certificate?"
status: "Draft design. No registration, recruitment or observation of participants."
depends_on: [TP01-A2, TP01-C741, TP01-T29]
keywords: [empirical epistemology, technological mediation, interpretability, randomised control, power]
---

# What happens if we rearrange the evidence without adding a single fact?

**Question.** Two dossiers with exactly the same facts can support the same inferences logically. Would arranging them in three aligned columns help researchers both accept a true result and reject a false attribution? This empirical conjecture about an interface cannot be derived from T1, T9 or T35. I offer only a design for future testing. There are no samples, observations or measured effects. No external registration or contact has taken place.

## 1. A falsifiable prediction

The intended participants are adults able to read mathematical literature in Chinese and trained in undergraduate mathematical analysis. Anyone who took part in a pilot of these materials or directly verified this version would be ineligible for the main study. Record prior knowledge of density, experience with Lean and familiarity with the problem before allocation. Do not exclude people afterwards according to correctness. Any institution wishing to carry out the study must separately arrange applicable review, consent and data protection. Implementation lies outside the remit of this project.

Use a single balanced between-group randomisation. Generate equal numbers of both group labels, shuffle uniformly and reveal assignments only after consent and confirmation of eligibility. Each participant sees one interface. Group C sees source, claim and location row by row in ordinary paragraphs. Group T sees three aligned columns. Both see six records from [the same corpus](stimuli.json) with identical order, punctuation, typography, time available, visible screen area and response controls. No additional colours, emphasis, hover material or certificate icons should suggest the right answers. Blinding participants to layout is difficult. Keep scoring software and the primary analyst blind to group identity until responses are frozen. First use a separate group to check whether both versions fit the same screen legibly and whether ambiguity or ceiling effects arise. After any changes freeze a new version before registering the main protocol.

- **Primary outcome.** One participant judges both initial statements correctly without feedback. Q1 requires accepting B as support for upper density, Q2 rejecting attribution of upper density to A’s final target. Any error, uncertainty or timeout on either question counts as failure of joint success. The 180-second limit starts when the material and questions are both visible. Present the two statements on one page in random vertical order. Allow revisions until submission. Do not drop records automatically for fast answers.
- **Secondary outcomes.** Report separately mistaken rejection of the true conclusion, mistaken acceptance of the wrong source, uncertainty rates, response times and confidence for each question. Withhold judgement about a unique historical intention in Q3. Q4 permits separate registration of both versions. For transfer, show both groups ordinary paragraphs in the same format and ask them to check the numerical witness for 12(i). Show these questions only after submission of the primary outcome. Allow 120 seconds on the transfer page. Withhold feedback until completion. If optional free responses are coded for explicit mention of the relevant formula and source, establish the coding manual and blinded inter-rater agreement criteria before data collection.
- **Reverse diagnostic.** A fall in affirmative responses alone would improve Q2 and might worsen Q1. Preserve both outcomes and their conjunction. If only Q1 and Q2 improve without transfer, the most we can conclude is improved performance on this material. Even improvements on both tasks cannot establish increased understanding, trust or a priori knowledge across mathematics.

## 2. Test and power specified in advance

Write $p_T,p_C$ for joint success rates in the two groups. The primary prediction is $p_T>p_C$. Analyse as assigned. With complete available data, use a one-sided Fisher exact test at level 0.025 for this single primary outcome. Report raw counts for the four cells, success rates for both groups, their difference and a two-sided 95% interval for the difference. To avoid choosing the interval after seeing the data, prespecify Newcombe’s combination of Wilson intervals without continuity correction for two independent binomial proportions. Report only estimates and intervals for secondary judgements and mark them exploratory. Do not decide whether to stop or increase the sample on the basis of significance before the target enrolment is reached.

With n people per group, let a participants in T and b in C get both statements right. Conditional on their total s, the one-sided probability under the null of equal success rates is

$$
\frac{\sum_{j=a}^{\min(n,s)}\binom nj \binom n{s-j}}
{\binom{2n}{s}}.
$$

Compare integers directly by multiplying by 40, avoiding floating-point error at the boundary. For each proposed pair of independent binomial success rates sum the joint probabilities over the rejection region. Begin with **0.45 and 0.65** as a design scenario and n = 40, 50, …, 210. The first listed size to reach 85% power is 130 per group. These rates illustrate costs and sensitivity. **No pilot data support them**, and there is no claim that the actual effect would be this large.

| Assumed paragraph rate | Assumed aligned rate | Rejection probability with 130 per group |
|---:|---:|---:|
| 45% | 45% | 1.97% |
| 45% | 55% | 33.20% |
| 45% | 60% | 64.78% |
| 45% | 65% | 88.63% |
| 55% | 75% | 90.67% |

The [integer calculation script](../TP01/verification/design.py) and [results retaining exact fractions](../TP01/verification/design-results.json) can each be used independently. The hypergeometric survival function in SciPy 1.17.0 separately checked the rejection classification of all 17,161 tables at n = 130 and joint binomial probabilities for the first four scenarios. The classifications agreed and values coincided to the precision shown. The design would probably miss a difference of ten percentage points. Nonsignificance would not establish absence of an effect.

**Attrition and bounds.** Record timeouts, deliberate nonresponse, technical loss and withdrawal. Distinguish timeouts scored zero from cases in which retaining responses is unlawful. Honour conditions of withdrawal and specify which assignment counts remain available. If data are genuinely missing, also report estimates from available records. Where missing counts are lawfully available, impute missing values in the two groups under best- and worst-case assignments and report bounds on the difference. A complete-case test after selective attrition cannot be presented as an unbiased result for everyone randomised. The power table assumes complete independent observations. Discussion among peers, clustering within classes and prior knowledge before randomisation may all affect interpretation.

## 3. The two tests answer different questions

The two inputs in T35 differ provably in information. Here the checkable facts are **exactly the same** across groups. Only layout varies. Failure of the empirical prediction would leave the argument about proof values failing to distinguish original witnesses intact, while weakening the design rationale that juxtaposition improves performance. Conversely, even if readers answer correctly from both source displays without prompting, that would not show that they could identify an original when only a proof value of a proposition really remains. Test identifiability, human performance and normative entitlement separately.
