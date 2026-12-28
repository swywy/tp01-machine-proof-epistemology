---
id: TP01-C741-L
type: "case-study-and-proof"
subject: "The existing disproof of the lower-density variant of 741(i) and the limits of its use"
source_class: [public proposal, versioned code, port record, analytical proof in this study]
status: "Original counterexample and disproof due to Pauzner. This study also gives the exact lower and upper densities of the named set’s self-sumset and the vectors of lower densities for arbitrary finite colourings."
related: [TP01-C741, TP01-C741-S, TP01-T1, TP01-T8]
---

# Provenance and transferability of the lower-density counterexample

## 1. How the evidence entered the record

An earlier [database snapshot](https://github.com/google-deepmind/formal-conjectures/blob/d9f6ffa8dd7fc2b8b597dd1f7a824d27b12b88af/FormalConjectures/ErdosProblems/741.lean#L51-L60) marks the problem open. A separate [proposal submitted by Ilia Pauzner on 29 October 2026](https://github.com/google-deepmind/formal-conjectures/pull/7679) acknowledges assistance from Gemini and links to the [formal target at aa88a549, lines 932–967](https://github.com/ilpauzner/formal-conjectures/blob/aa88a549a5c17fce7cc97aef62949ebab69e2fb9/FormalConjectures/ErdosProblems/741.lean#L932-L967). This is the negation of the entire lower-density claim. Positivity is inside the quantifiers. Other problems have placeholder declarations. A target check cannot be generalised to the whole file.

The [port dated 27 November 2026](https://github.com/lefttosolve2/open-math-agents/blob/4cf3c8a08f12430426461790190c76627c007abd/proofs/Erdos741.erdos_741.variants.lower.lean#L16-L24) credits the original author and file. [Left to Solve](https://lefttosolve.com/p/Erdos741.erdos_741.variants.lower) reports that the port passed its checks. The [corresponding ProofXiv entry](https://proofxiv.org/problems/erdos-problem-741-erdos-741-variants-lower) in turn reports the Left to Solve result. These cannot simply count as three independent mathematical approaches. At the check on 28 December 2026 [proposal #7679](https://github.com/google-deepmind/formal-conjectures/pull/7679) remained open. Its head commit and the proof commit it links to are distinct records. [Left to Solve #5190](https://github.com/lefttosolve2/open-math-agents/pull/5190) merged on 27 November. In the latter file line 840 is still inside an auxiliary lemma. The final declaration [`OMA.disproof`](https://github.com/lefttosolve2/open-math-agents/blob/4cf3c8a08f12430426461790190c76627c007abd/proofs/Erdos741.erdos_741.variants.lower.lean#L864-L896) occurs at lines 864–896. See [source metadata](../TP01/evidence/741-records.json). This traces public provenance without deciding global priority.

The [line-comparison script](../TP01/replay/lineage.py) and [output](../TP01/evidence/741-lineage.json) preserve reproducible evidence. Remove blank lines, leading category attributes and whole-line comments from lines 51–924 of the original and 26–858 of the port, and strip trailing whitespace. Both retain 769 lines. The two differences are irreducibility annotations on RParam and getCfg. Removing those annotations yields identical texts. The final 32 proof-body lines, 936–967 in the original and 865–896 in the port, match exactly. The theorem signatures are written differently. The port takes the type of a database declaration. Text similarity did not replace target checking. Lines 42–102 of the density definition file also coincide between Pauzner’s original dependencies and the APN environment used here.

**Attribution.** The negative lower-density answer, counterexample, configuration scheme, digit conditions and two counting ideas all come from Pauzner’s code. Below I reuse the construction and rework the derivation, counting complete periods exactly to obtain lower density $1/8$ and upper density 1 of its self-sumset, then give all lower-density vectors of colourings. From line 734 the original uses $3/256$ as a positive lower bound, with no claim of exactness. I record the quantitative arguments here as additional derivations without claiming priority. Sections 4–7 give analytical proofs. The exact lower and upper densities for the particular original set’s self-sumset subsequently received [separate Lean proofs](741-separation.md) in this project. The attainable vectors for arbitrary numbers of colours remain analytical results. None of these additions forms part of the original public declaration.

## 2. One counterexample, three conclusions

Let $A$ be [Pauzner’s CounterexampleA](https://github.com/ilpauzner/formal-conjectures/blob/aa88a549a5c17fce7cc97aef62949ebab69e2fb9/FormalConjectures/ErdosProblems/741.lean#L185-L225), defined at [lines 360–374](https://github.com/ilpauzner/formal-conjectures/blob/aa88a549a5c17fce7cc97aef62949ebab69e2fb9/FormalConjectures/ErdosProblems/741.lean#L360-L374) of the same file. Write $c_S(n)=|S∩[0,n)|$, with $\ell,u$ denoting lower and upper density respectively.

> **Proposition.** We have $\ell(A)=0,\ u(A)=1$ and
> $$
> \ell(A+A)=1/8,\qquad u(A+A)=1 .
> $$
> For fixed $r≥2$ partition A into r pairwise disjoint parts $C_i$. The attainable vectors $d_i=\ell(C_i+C_i)$ are exactly those satisfying
> $$
> 0≤d_i≤1/8,\qquad |\{i:d_i>0\}|≤1 .
> $$
> Each vector can be realised with $u(C_i+C_i)=1$ simultaneously for every colour, and with every class infinite.

Thus A refutes the positive-lower-density variant. It fails even the premise on the parent self-sumset for natural density. It also allows two colour self-sumsets both to reach upper density 1. Compare the [natural-density counterexample](741-spectrum.md). Although both proofs answer no, the two **particular counterexamples** cannot be exchanged.

## 3. Reconstructing the set

Include $[0,16)$ initially. Starting at $M=M_0=16$, at stage $k=0,1,\ldots$ put successively
$$
q=k+2,\quad m=2q,\quad d=2m^2,\quad B=8m^3,\quad Q=B^{d+1},
$$
$$
L=4MQ,\quad D=4mL,\quad P=2mD,\quad N_0=10mP=80m^3L.
$$
Here $N_0$ is local to the current stage. Use left-closed, right-open integer intervals throughout. First add the following.

1. The whole interval $I=[M,L)$.
2. The multiples $J=\{aL:1≤a<80m^3\}$.
3. There are m groups of $2m$ special numbers each. Put the pairs $(j,u)$ in bijection with $1,\dots,d$ and denote the index by $\tau(j,u)$, where $0≤j<m,\ 0≤u<2m$. The special numbers are
$$
h_{j,u}=(j+1)D+B^{\tau(j,u)} .
$$

Each configuration selects q distinct groups and m distinct special numbers in each, labelling the selected numbers in order with $0,\ldots,m-1$. Unselected numbers have coefficient zero. Selected ones have their label as coefficient. Write $a_t$ for the digit coefficients, $1≤t≤d$. As in the source, enumerate all ordered choices. Let R be the number of configurations, with $R≥1$. Assign them successive intervals $[N_j,N_{j+1})$, where $N_{j+1}=4mN_j$. Write $[S,T)$ for any configuration interval, with $T=4mS$. The next stage starts at $M_{k+1}=N_R$.

Write $x_t=\lfloor x/B^t\rfloor\bmod B$ and for this configuration define
$$
\phi(x)=x_0+\sum_{t=1}^{d}a_t x_t \pmod m .
$$
In the interval include all w satisfying these three conditions. Call this set W.
$$
w\bmod P<D/2,\qquad w_t≤B-2\ (1≤t≤d),\qquad \phi(w)=0 .
$$

All sets lie within the stage. In particular $0<B^{\tau}≤Q/B<D/2$, so the special numbers exceed L, lie below P and differ from the multiples of L in J. For the last point $L$ divides $D$ while $0<B^\tau<L$. The stages do not overlap, nor do configuration intervals. Since $Q$ divides $D/2,L,P$, the subsequent digit reductions and periodic counts are legitimate. This reformats the original definitions. The particular order of configurations does not affect the proof.

## 4. Additional counts from a complete period

Both endpoints of each configuration interval are multiples of P. In any complete P-period the number of W points is
$$
w_k=\frac{D}{2m}\,\eta_k,\qquad
\eta_k=(1-1/B)^d \longrightarrow 1 .
$$
Indeed, the first $D/2$ positions contain $D/(2Q)$ full Q-blocks. Within each block the upper d digits each have $B-1$ choices. Given these, $B/m$ choices of the low digit give $\phi=0$. Also $1-\eta_k≤d/B=1/(4m)$. These counts are independent of the configuration.

Select any $z_k$ members of W in the period, where $0≤z_k≤w_k$. Add each member separately to all $qm$ special numbers selected in the configuration. This yields **exactly $qm z_k$ distinct sums in the same P-period**.

- The sum stays in the period. Its offset within the period is less than $D/2+mD+Q/B<(m+1)D≤P$.
- The interval $[(j+1)D,(j+2)D)$ containing the offset of the sum identifies group j.
- Adding $(j+1)D$ leaves the low digits modulo Q unchanged. When $B^\tau$ is added, position $\tau$ produces no carry. Thus the sum’s $\phi$ equals the label of the special number. This uniquely identifies the selected special number in the known group. Subtraction then identifies w uniquely.

Put $\lambda_k=qm z_k/P$. Keeping all points gives $\lambda_k=\eta_k/8$. For fixed $0≤t≤1$ keep only $z_k=\lfloor t w_k\rfloor$ points per period. Then
$$
0≤t\eta_k/8-\lambda_k<qm/P=1/(16L).
$$
Hence $\lambda_k\to t/8$. Here $qm/P=m/(4D)$, and $D=4mL$ gives the final equality.

## 5. An upper bound at configuration endpoints and the disproof

Let $E⊆A$ and consider sums below $T=4mS$. Call summands below S old and those in the current configuration interval new. The classification of old summands follows [Pauzner, lines 794–924](https://github.com/ilpauzner/formal-conjectures/blob/aa88a549a5c17fce7cc97aef62949ebab69e2fb9/FormalConjectures/ErdosProblems/741.lean#L794-L924). Every term below L and all W terms of previous configurations in the stage have residue modulo P less than $D/2$.

| Source | Range of sums | Count bound |
|---|---|---:|
| Two old terms | $[0,2S)$ | $T/(2m)$ |
| Two new terms, or one new and an old term with small residue | Residue modulo P below D | $T/(2m)$ |
| New term plus a member of J or an unselected special number | $\phi=0$ | $T/m$ |
| New term plus a selected special number | At most $qm$ sums per new term | $qm\,|E∩[S,T)|$ |

The third row uses that members of J are multiples of Q, or that the coefficient corresponding to an unselected special number is zero and there is no carry. Since $B\mid T$, each aligned interval of length B has exactly $B/m$ points satisfying $\phi=0$. No disjointness of the four rows is needed.

If E retains at most $z_k$ members of W per period, then
$$
c_{E+E}(T)/T≤2/m+\lambda_k .
$$
If E contains none of the special numbers selected for this configuration, the bound drops to $2/m$.

**Core of the existing disproof.** Partition A into two colours arbitrarily. In each group at least m special numbers have one colour, and in at least q groups the same colour can be chosen. Some enumerated configuration therefore selects special numbers all of one colour. At the corresponding T the proportion of the other colour’s self-sumset is at most $2/m$. Across infinitely many stages at least one fixed colour meets this bound infinitely often, so its self-sumset has lower density 0. If two disjoint subsets both had self-sumsets of positive lower density, allocating the remaining elements to one of them would give a contradiction. Hence in any r-colouring at most one entry is strictly positive.

## 6. A lower bound for all prefixes and the exact value

Suppose E contains the initial interval, all of J and all special numbers, and selects exactly $z_k=\lfloor t w_k\rfloor$ W terms per P-period. Require E to retain at least the points of each I whose residues modulo 8 belong to $X=\{0,1,3,4\}$. Taking $t=1$ and keeping all of I gives A.

**First half of a stage.** For $M≤n≤L$, every integer from $M+7$ through $n-1$ is a sum of a multiple of 8 in I and an element of the initial interval. Thus
$$
c_{E+E}(n)≥c_{E+E}(M)+n-M-7 .
$$
For $L≤n≤N_0$ translate the retained part of I by 0 and by the members of J. Each complete block of length L contributes at least $(L-M)/2-4$ without overlap. Put $a=\lfloor n/L\rfloor≥1$. Then $aL/n≥1/2$, so every prefix proportion in this range is at least $1/4-M/(4L)-2/L$.

**Second half of a stage.** For $N_0≤n≤M_{k+1}$, the two ends of every configuration are aligned to P, so we can sum over all complete periods. No matter how many configurations there are, we lose at most one partial period at n.
$$
c_{E+E}(n)≥c_{E+E}(N_0)+\lambda_k P\left\lfloor\frac{n-N_0}{P}\right\rfloor.
$$
The proportion at the first endpoint is eventually at least $1/8$ and $\lambda_k≤1/8$. Hence for sufficiently large k the proportion throughout this range is at least $\lambda_k-\lambda_k/(10m)$. In particular the proportion at the start of the next stage is at least $t/8-o(1)$. Substitute this into the first inequality for the first half, take the smaller of $c(M)/M$ and 1 and subtract $7/M$. This covers the entire interval from M to L as well. Together the three ranges give $\ell(E+E)≥t/8$. The endpoint upper bound of §5 supplies the converse inequality.

Thus $\ell(A+A)=1/8$. At $n=L$ we have $c_A(L)/L≥1-M/L\to1$, and $0∈A$, so $u(A)=u(A+A)=1$. At any right configuration endpoint $c_A(T)/T≤1/(4m)+w_k/P≤1/(4m)+1/(4m^2)$ and therefore $\ell(A)=0$.

## 7. Realising every colouring vector

For the sole colour E whose target may be positive put $t=8d_E$. With all targets zero, designate any colour E. Give E the initial interval, J, every special number, any $\lfloor t w_k\rfloor$ W elements per period and the points in I with residues in X modulo 8. At each stage give all unallocated terms to one other colour, rotating through the remaining colours. Section 6 gives $\ell(E+E)=d_E$. Every other colour has no J or special numbers at the current stage. All its earlier-stage terms are below M. Hence below $T$ each of its summands has residue modulo P less than $D/2$. Its self-sumset proportion is at most $D/P=1/(2m)$, giving lower density 0.

Finally $X+X$ and $Y+Y$ both cover every residue modulo 8, where $Y=\{2,5,6,7\}$. For $2M+7≤n≤2L-9$ the integers a for which $a,n-a$ both belong to I form an interval of at least eight consecutive integers. We can therefore choose both terms in the required set of residue classes. The self-sumsets of E and the other colour on duty at this stage cover the whole displayed range. Each colour attains $1-o(1)$ on the prefix of length $2L$ infinitely often. The upper densities are all 1 and every colour class is infinite. Section 5 and $C_i+C_i⊆A+A$ give the upper bounds on the lower densities. This proves the proposition.

**Scope.** This section neither characterises every joint vector of lower and upper densities nor claims a new solution to problem 741(i). It offers a direct test of whether agreeing answers imply the sufficiency of a single counterexample. Record the direction of numerical bounds and the scope of the statement separately.
